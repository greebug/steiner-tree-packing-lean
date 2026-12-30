/-
  Kriesell/ClaimCBranchH.lean (prototype: work/WS3_ClaimC_BranchH_Proto.lean)
  Step 5.2 (Unified Branch H Solver `child_atom_branchH`) AND Lemma 5.1 Bridge
  (`smartDropColoop_of_childAtom`) for Claim C (`reference/simplified_proof_v1.md`).

  Dependencies: `Kriesell.AtomDecomp`, `Kriesell.IterativeRounding`, `Kriesell.ClaimCMatroids`
  ONLY (zero dependency on `AtomGluing` or `ClaimB`; all internal helpers are `private`
  or `bh`-prefixed so `ClaimC.lean` can import both `ClaimB` and `ClaimCBranchH` with
  zero name collisions).

  Pure Lean 4.37.0 core (`Init` only): ZERO Mathlib, ZERO external dependencies,
  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`.
-/

import Kriesell.AtomDecomp
import Kriesell.IterativeRounding
import Kriesell.ClaimCMatroids

namespace Kriesell

open KriesellPilot

/-! ## 1. Private Elementary `Nat` / `Q` / `sumFin` / `partsHit` / Tree-Assignment Helpers -/

private theorem bh_foldr_eq_listSum {α : Type u} (l : List α) (f : α → Nat) :
    l.foldr (fun x acc => f x + acc) 0 = listSum l f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, listSum, ih]

private theorem bh_sumFin_eq_listSum {n : Nat} (f : Fin n → Nat) :
    sumFin n f = listSum (List.finRange n) f :=
  bh_foldr_eq_listSum (List.finRange n) f

private theorem bh_sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  rw [bh_sumFin_eq_listSum, listSum_const, length_finRange]

private theorem bh_sumFin_b2n {n : Nat} (p : Fin n → Bool) :
    sumFin n (fun i => b2n (p i)) = (List.finRange n).countP p := by
  rw [bh_sumFin_eq_listSum, listSum_b2n]

private theorem bh_listSum_ite_const {α : Type u} (l : List α) (p : α → Bool) (c : Nat) :
    listSum l (fun a => if p a then c else 0) = c * l.countP p := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [listSum, ih, countP_cons_b2n]
    unfold b2n
    cases p a <;> simp [Nat.mul_add] <;> omega

private theorem bh_sumFin_single {n : Nat} (v : Fin n) (f : Fin n → Nat) :
    sumFin n (fun x => if x == v then f x else 0) = f v := by
  rw [bh_sumFin_eq_listSum, listSum_finRange_ite_beq]

private theorem bh_sumFin_le_of_mem {n : Nat} (f : Fin n → Nat) (v : Fin n) :
    f v ≤ sumFin n f := by
  rw [← bh_sumFin_single v f]
  apply sumFin_le
  intro x
  cases (x == v) <;> simp

private theorem bh_sumFin_add_two_le {n : Nat} (f : Fin n → Nat) {v1 v2 : Fin n} (hne : v1 ≠ v2) :
    f v1 + f v2 ≤ sumFin n f := by
  have h1 : f v1 + f v2 = sumFin n (fun x => (if x == v1 then f x else 0) + (if x == v2 then f x else 0)) := by
    rw [sumFin_add, bh_sumFin_single, bh_sumFin_single]
  rw [h1]
  apply sumFin_le
  intro x
  cases h1x : (x == v1)
  · cases (x == v2) <;> simp
  · have hx1 : x = v1 := beq_iff_eq.mp h1x
    have h2x : (x == v2) = false := by
      cases h : (x == v2)
      · rfl
      · exact absurd (hx1.symm.trans (beq_iff_eq.mp h)) hne
    rw [h2x]; simp

private theorem bh_sumFinQ_mul_right {m : Nat} (f : Fin m → Q) (c : Q) :
    sumFinQ m (fun i => f i * c) = sumFinQ m f * c := by
  have h1 : sumFinQ m (fun i => f i * c) = sumFinQ m (fun i => c * f i) :=
    sumFinQ_congr (fun i => Q.mul_comm (f i) c)
  rw [h1, sumFinQ_const_mul, Q.mul_comm]

private theorem bh_sumSubsetQ_congr_pred {m : Nat} (z : Fin m → Q) {A B : Fin m → Bool}
    (h : ∀ e, A e = B e) : sumSubsetQ z A = sumSubsetQ z B :=
  sumSubsetQ_congr (fun e => by rw [h e])

private theorem bh_numParts_pos {n : Nat} (hn : 0 < n) (p : Fin n → Fin n) :
    1 ≤ numParts p := by
  unfold numParts
  have hpos : 0 < (List.finRange n).countP (fun c => (List.finRange n).any (fun x => p x == c)) :=
    (countP_pos_iff _ _).mpr ⟨p ⟨0, hn⟩, mem_finRange _,
      List.any_eq_true.mpr ⟨⟨0, hn⟩, mem_finRange _, beq_self_eq_true _⟩⟩
  omega

private theorem bh_numParts_le {n : Nat} (p : Fin n → Fin n) : numParts p ≤ n := by
  unfold numParts
  have h := countP_le_length (fun c => (List.finRange n).any (fun x => p x == c)) (List.finRange n)
  rw [length_finRange] at h; exact h

private def bh_isPartRep {n : Nat} (p : Fin n → Fin n) (c : Fin n) : Bool :=
  (List.finRange n).any (fun x => p x == c)

private def bh_partOf {n : Nat} (p : Fin n → Fin n) (c x : Fin n) : Bool :=
  p x == c

private theorem bh_part_nonempty_of_rep {n : Nat} {p : Fin n → Fin n} {c : Fin n}
    (hc : bh_isPartRep p c = true) : NonemptySet (bh_partOf p c) := by
  have ⟨x, _, hpx⟩ := List.any_eq_true.mp hc
  exact ⟨x, hpx⟩

private def bh_hyperCut {n m : Nat} (inc : Fin m → Fin n → Bool) (Z : Fin n → Bool) (h : Fin m) : Bool :=
  (List.finRange n).any (fun x => inc h x && Z x) &&
  (List.finRange n).any (fun y => inc h y && !Z y)

private def bh_partsHit {n m : Nat} (inc : Fin m → Fin n → Bool) (p : Fin n → Fin n) (h : Fin m) : Nat :=
  (List.finRange n).countP (fun c => (List.finRange n).any (fun x => inc h x && (p x == c)))

private theorem bh_partsHit_le_card {n m : Nat} (inc : Fin m → Fin n → Bool)
    (p : Fin n → Fin n) (h : Fin m) : bh_partsHit inc p h ≤ setCard (inc h) := by
  unfold bh_partsHit setCard
  let f : Fin n → Fin n := fun c =>
    if hc : ∃ x : Fin n, inc h x = true ∧ p x = c then Classical.choose hc else c
  apply countP_le_of_inj_map (List.finRange n) (List.finRange n) _ _ f (noDup_finRange n)
  · intro _ _ _; exact mem_finRange _
  · intro c _ hc
    have ⟨x, _, hx⟩ := List.any_eq_true.mp hc
    have ⟨hinc, hpx⟩ := Bool.and_eq_true_iff.mp hx
    have hex : ∃ y : Fin n, inc h y = true ∧ p y = c := ⟨x, hinc, beq_iff_eq.mp hpx⟩
    dsimp only [f]; simp only [hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).1
  · intro c1 _ c2 _ hc1 hc2 hfeq
    have ⟨x1, _, hx1⟩ := List.any_eq_true.mp hc1
    have ⟨hinc1, hpx1⟩ := Bool.and_eq_true_iff.mp hx1
    have hex1 : ∃ y : Fin n, inc h y = true ∧ p y = c1 := ⟨x1, hinc1, beq_iff_eq.mp hpx1⟩
    have ⟨x2, _, hx2⟩ := List.any_eq_true.mp hc2
    have ⟨hinc2, hpx2⟩ := Bool.and_eq_true_iff.mp hx2
    have hex2 : ∃ y : Fin n, inc h y = true ∧ p y = c2 := ⟨x2, hinc2, beq_iff_eq.mp hpx2⟩
    dsimp only [f] at hfeq
    simp only [hex1, hex2, ↓reduceDIte] at hfeq
    have hp1 := (Classical.choose_spec hex1).2
    have hp2 := (Classical.choose_spec hex2).2
    rw [hfeq] at hp1
    exact hp1.symm.trans hp2

private theorem bh_partsHit_le_numParts {n m : Nat} (inc : Fin m → Fin n → Bool)
    (p : Fin n → Fin n) (h : Fin m) : bh_partsHit inc p h ≤ numParts p := by
  unfold bh_partsHit numParts
  apply countP_le_of_imp
  intro c hc
  have ⟨x, hx, hxp⟩ := List.any_eq_true.mp hc
  exact List.any_eq_true.mpr ⟨x, hx, (Bool.and_eq_true_iff.mp hxp).2⟩

private theorem bh_crossesPart_iff {n m : Nat} (inc : Fin m → Fin n → Bool)
    (p : Fin n → Fin n) (h : Fin m) :
    crossesPart inc p h = true ↔
      ∃ u v : Fin n, inc h u = true ∧ inc h v = true ∧ p u ≠ p v := by
  unfold crossesPart
  simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · intro ⟨u, _, hu, v, _, hv, hne⟩
    refine ⟨u, v, hu, hv, fun heq => ?_⟩
    rw [heq] at hne; simp at hne
  · intro ⟨u, v, hu, hv, hne⟩
    exact ⟨u, mem_finRange u, hu, v, mem_finRange v, hv, bne_eq_true_of_ne hne⟩

private theorem bh_crossesPart_iff_two_le_partsHit {n m : Nat} (inc : Fin m → Fin n → Bool)
    (p : Fin n → Fin n) (h : Fin m) :
    crossesPart inc p h = true ↔ 2 ≤ bh_partsHit inc p h := by
  rw [bh_crossesPart_iff]
  unfold bh_partsHit
  change _ ↔ 2 ≤ setCard (fun c => (List.finRange n).any (fun x => inc h x && (p x == c)))
  rw [setCard_ge_two_iff]
  constructor
  · intro ⟨u, v, hu, hv, hne⟩
    refine ⟨p u, p v, hne,
      List.any_eq_true.mpr ⟨u, mem_finRange u, by rw [hu, beq_self_eq_true]; rfl⟩,
      List.any_eq_true.mpr ⟨v, mem_finRange v, by rw [hv, beq_self_eq_true]; rfl⟩⟩
  · intro ⟨ca, cb, hne, hca, hcb⟩
    have ⟨u, _, hu⟩ := List.any_eq_true.mp hca
    have ⟨v, _, hv⟩ := List.any_eq_true.mp hcb
    have ⟨hiu, hpu⟩ := Bool.and_eq_true_iff.mp hu
    have ⟨hiv, hpv⟩ := Bool.and_eq_true_iff.mp hv
    exact ⟨u, v, hiu, hiv, by rw [beq_iff_eq.mp hpu, beq_iff_eq.mp hpv]; exact hne⟩

private theorem bh_sum_hyperCut_parts {n m : Nat} (inc : Fin m → Fin n → Bool)
    (p : Fin n → Fin n) (h : Fin m) :
    sumFin n (fun c => if bh_isPartRep p c then b2n (bh_hyperCut inc (bh_partOf p c) h) else 0) =
    if crossesPart inc p h then bh_partsHit inc p h else 0 := by
  cases hcr : crossesPart inc p h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine Eq.trans (sumFin_congr (fun c => ?_)) (sumFin_zero n)
    cases bh_isPartRep p c
    · rfl
    · simp only [↓reduceIte]
      cases hcut : bh_hyperCut inc (bh_partOf p c) h
      · rfl
      · exfalso
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hcut
        have ⟨u, _, hu⟩ := List.any_eq_true.mp h1
        have ⟨v, _, hv⟩ := List.any_eq_true.mp h2
        have ⟨hiu, hpu⟩ := Bool.and_eq_true_iff.mp hu
        have ⟨hiv, hpv⟩ := Bool.and_eq_true_iff.mp hv
        have hne : p u ≠ p v := by
          intro heq
          unfold bh_partOf at hpu hpv
          rw [heq] at hpu; rw [hpu] at hpv; cases hpv
        have ht := (bh_crossesPart_iff inc p h).mpr ⟨u, v, hiu, hiv, hne⟩
        rw [ht] at hcr; cases hcr
  · simp only [↓reduceIte]
    unfold bh_partsHit
    rw [← bh_sumFin_b2n]
    apply sumFin_congr; intro c
    have ⟨u0, v0, hu0, hv0, hne0⟩ := (bh_crossesPart_iff inc p h).mp hcr
    cases hhit : (List.finRange n).any (fun x => inc h x && (p x == c))
    · cases bh_isPartRep p c
      · rfl
      · simp only [↓reduceIte]
        have hcf : bh_hyperCut inc (bh_partOf p c) h = false := by
          unfold bh_hyperCut bh_partOf; rw [hhit]; rfl
        rw [hcf]
    · have ⟨x, hx, hxp⟩ := List.any_eq_true.mp hhit
      have hrep : bh_isPartRep p c = true :=
        List.any_eq_true.mpr ⟨x, hx, (Bool.and_eq_true_iff.mp hxp).2⟩
      simp only [hrep, ↓reduceIte]
      have hout : (List.finRange n).any (fun y => inc h y && !bh_partOf p c y) = true := by
        cases decEq (p u0) c with
        | isTrue heq =>
          refine List.any_eq_true.mpr ⟨v0, mem_finRange v0, ?_⟩
          rw [hv0, Bool.true_and]; unfold bh_partOf
          have hvf : (p v0 == c) = false := beq_eq_false_of_ne (fun h => hne0 (heq.trans h.symm))
          rw [hvf]; rfl
        | isFalse hneq =>
          refine List.any_eq_true.mpr ⟨u0, mem_finRange u0, ?_⟩
          rw [hu0, Bool.true_and]; unfold bh_partOf
          rw [beq_eq_false_of_ne hneq]; rfl
      have hct : bh_hyperCut inc (bh_partOf p c) h = true := by
        unfold bh_hyperCut bh_partOf at hout ⊢
        rw [hhit, hout]; rfl
      rw [hct]

private theorem bh_partsHit_two_of_card_two {n m : Nat} {inc : Fin m → Fin n → Bool}
    {p : Fin n → Fin n} {h : Fin m} (hcard : setCard (inc h) = 2) :
    bh_partsHit inc p h = if crossesPart inc p h then 2 else 1 := by
  have hle2 : bh_partsHit inc p h ≤ 2 := hcard ▸ bh_partsHit_le_card inc p h
  cases hcr : crossesPart inc p h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt2 : bh_partsHit inc p h < 2 := by
      cases Nat.lt_or_ge (bh_partsHit inc p h) 2 with
      | inl hlt => exact hlt
      | inr hge => rw [(bh_crossesPart_iff_two_le_partsHit inc p h).mpr hge] at hcr; cases hcr
    have hpos : 1 ≤ bh_partsHit inc p h := by
      have ⟨x, hx⟩ := (setCard_pos_iff (inc h)).mp (by omega)
      unfold bh_partsHit
      exact (countP_pos_iff _ _).mpr ⟨p x, mem_finRange (p x),
        List.any_eq_true.mpr ⟨x, mem_finRange x, by rw [hx, beq_self_eq_true]; rfl⟩⟩
    omega
  · simp only [↓reduceIte]
    have hge2 := (bh_crossesPart_iff_two_le_partsHit inc p h).mp hcr
    omega

private theorem bh_crossesPart_eq_meetPart_of_numParts_eq {n m k : Nat}
    (inc : Fin m → Fin n → Bool) (P : Fin k → Fin n → Fin n) {i : Fin k}
    (heq : numParts (P i) = numParts (meetPart P)) (h : Fin m) :
    crossesPart inc (P i) h = crossesPart inc (meetPart P) h := by
  have hiff := coarsens_eq_of_numParts_eq
    (fun x y hxy => (meetPart_eq_iff P x y).mp hxy i) heq
  cases h1 : crossesPart inc (P i) h <;> cases h2 : crossesPart inc (meetPart P) h
  · rfl
  · exfalso
    have ⟨u, v, hu, hv, hne⟩ := (bh_crossesPart_iff inc (meetPart P) h).mp h2
    have hne' : P i u ≠ P i v := fun he => hne ((hiff u v).mp he)
    have ht := (bh_crossesPart_iff inc (P i) h).mpr ⟨u, v, hu, hv, hne'⟩
    rw [ht] at h1; cases h1
  · exfalso
    have ⟨u, v, hu, hv, hne⟩ := (bh_crossesPart_iff inc (P i) h).mp h1
    have hne' : meetPart P u ≠ meetPart P v := fun he => hne ((hiff u v).mpr he)
    have ht := (bh_crossesPart_iff inc (meetPart P) h).mpr ⟨u, v, hu, hv, hne'⟩
    rw [ht] at h2; cases h2
  · rfl

private def bh_findEdgeInList {n m : Nat} (h : Fin m) :
    List (Fin m × Fin n × Fin n) → Option (Fin n × Fin n)
  | [] => none
  | (h', a, b) :: rest => if h' == h then some (a, b) else bh_findEdgeInList h rest

private theorem bh_findEdgeInList_eq_some_iff {n m : Nat} {h : Fin m} {a b : Fin n} :
    ∀ {l : List (Fin m × Fin n × Fin n)}, NoDup (l.map Prod.fst) →
      (bh_findEdgeInList h l = some (a, b) ↔ (h, a, b) ∈ l)
  | [], _ => ⟨fun hc => (by cases hc), fun hm => nomatch hm⟩
  | (h', a', b') :: rest, .cons hnot hnd => by
    unfold bh_findEdgeInList
    cases hh : (h' == h)
    · simp only [Bool.false_eq_true, ↓reduceIte, bh_findEdgeInList_eq_some_iff hnd]
      constructor
      · intro hm; exact List.Mem.tail _ hm
      · intro hm
        cases hm with
        | head => rw [beq_self_eq_true] at hh; cases hh
        | tail _ h' => exact h'
    · simp only [↓reduceIte]
      have heq : h' = h := beq_iff_eq.mp hh
      subst heq
      constructor
      · intro hs
        injection hs with hp
        injection hp with ha hb
        subst ha; subst hb
        exact List.Mem.head _
      · intro hm
        cases hm with
        | head => rfl
        | tail _ hrest =>
          exact absurd (List.mem_map.mpr ⟨(h', a, b), hrest, rfl⟩) hnot

private def bh_assignOfTreesAux {n m k : Nat} (Trees : Fin k → List (Fin m × Fin n × Fin n))
    (h : Fin m) : List (Fin k) → Option (Fin k × Fin n × Fin n)
  | [] => none
  | i :: rest =>
    match bh_findEdgeInList h (Trees i) with
    | some (a, b) => some (i, a, b)
    | none => bh_assignOfTreesAux Trees h rest

private def bh_assignOfTrees {n m k : Nat} (Trees : Fin k → List (Fin m × Fin n × Fin n))
    (h : Fin m) : Option (Fin k × Fin n × Fin n) :=
  bh_assignOfTreesAux Trees h (List.finRange k)

private theorem bh_assignOfTrees_eq_some_iff {n m k : Nat}
    {Trees : Fin k → List (Fin m × Fin n × Fin n)}
    (hnd : ∀ i, NoDup ((Trees i).map Prod.fst))
    (hdisj : ∀ i j, i ≠ j → ∀ e1 ∈ Trees i, ∀ e2 ∈ Trees j, e1.1 ≠ e2.1)
    {h : Fin m} {i : Fin k} {a b : Fin n} :
    bh_assignOfTrees Trees h = some (i, a, b) ↔ (h, a, b) ∈ Trees i := by
  have haux : ∀ (l : List (Fin k)), NoDup l →
      (bh_assignOfTreesAux Trees h l = some (i, a, b) ↔ i ∈ l ∧ (h, a, b) ∈ Trees i) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨fun hc => (by cases hc), fun ⟨hm, _⟩ => nomatch hm⟩
    | cons c cs ih =>
      intro hndl
      cases hndl with
      | cons hnot hnd' =>
        unfold bh_assignOfTreesAux
        cases hf : bh_findEdgeInList h (Trees c) with
        | some p =>
          cases p with | mk a' b' =>
          have hmem_c : (h, a', b') ∈ Trees c := (bh_findEdgeInList_eq_some_iff (hnd c)).mp hf
          constructor
          · intro hs
            injection hs with ht
            injection ht with hc1 hab
            injection hab with ha1 hb1
            subst hc1; subst ha1; subst hb1
            exact ⟨List.Mem.head _, hmem_c⟩
          · intro ⟨hi_mem, hmem_i⟩
            cases hi_mem with
            | head =>
              have hf2 : bh_findEdgeInList h (Trees i) = some (a, b) :=
                (bh_findEdgeInList_eq_some_iff (hnd i)).mpr hmem_i
              rw [hf] at hf2
              injection hf2 with hp; injection hp with ha1 hb1; subst ha1; subst hb1; rfl
            | tail _ hi_cs =>
              have hne : c ≠ i := fun heq => hnot (heq ▸ hi_cs)
              exact absurd rfl (hdisj c i hne (h, a', b') hmem_c (h, a, b) hmem_i)
        | none =>
          rw [ih hnd']
          constructor
          · intro ⟨hi_cs, hmem_i⟩; exact ⟨List.Mem.tail _ hi_cs, hmem_i⟩
          · intro ⟨hi_mem, hmem_i⟩
            cases hi_mem with
            | head =>
              have hf2 : bh_findEdgeInList h (Trees i) = some (a, b) :=
                (bh_findEdgeInList_eq_some_iff (hnd i)).mpr hmem_i
              rw [hf] at hf2; cases hf2
            | tail _ hi_cs => exact ⟨hi_cs, hmem_i⟩
  unfold bh_assignOfTrees
  rw [haux (List.finRange k) (noDup_finRange k)]
  exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨mem_finRange i, hm⟩⟩

private theorem bh_trimReach_to_adjReach {n m : Nat} {T : List (Fin m × Fin n × Fin n)}
    (adj : Fin n → Fin n → Prop)
    (hstep : ∀ e ∈ T, adj e.2.1 e.2.2 ∧ adj e.2.2 e.2.1)
    {x y : Fin n} (hr : TrimReach T x y) : AdjReach adj x y := by
  induction hr with
  | refl z => exact AdjReach.refl z
  | step e he hlink _ ih =>
    have ⟨h1, h2⟩ := hstep e he
    cases hlink with
    | inl hl =>
      rw [← hl.1]
      rw [← hl.2] at ih
      exact AdjReach.step h1 ih
    | inr hl =>
      rw [← hl.2]
      rw [← hl.1] at ih
      exact AdjReach.step h2 ih

/-! ## 2. Public Branch H Parameters & Private Child-Atom Cut Identities `(TC)`, `(⋆_0)`, `(⋆)`, `(⋆⋆)` -/

/-- Total `Q`-edge count `C_tot` of a child atom. -/
def bhCtot {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) : Nat :=
  (List.finRange M).countP (fun h => (inst.kind h).isQEdge)

/-- Exact scaled LP target `T_LP(v) = 2 * (L - k - bUsed v) - totalQ v - 1[totalQ v > 0]`. -/
def bhTLP {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  2 * (L - k - inst.bUsed v) - inst.totalQ v - (if 0 < inst.totalQ v then 1 else 0)

/-- Standard vertex-edge weight `W(h, v) ∈ {0, 1, 2}` on `H0^+ ⊔ Q`. -/
def bhEdgeWeight {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (h : Fin M) (v : Fin n') : Nat :=
  if (inst.kind h).isH0Plus && inst.inc h v then 2
  else if (inst.kind h).isQEdge && inst.inc h v then 1 else 0

/-- Scaled standard weight numerator `L * z_h ∈ {k, 2k, 3k}` on `(H0_3, H0_2 ⊔ I0_3, Q)`. -/
def bhStdWeightNum {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) : Nat :=
  match inst.kind h with
  | .h0_3 => 3 * k
  | .h0_2 | .i0_3 => 2 * k
  | .qEdge _ => k

/-- Scaled standard LP load `2 * L * L_v(z)` on `D = ∅`. -/
def bhStdWeightSum {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  sumFin M (fun h => bhEdgeWeight inst h v * bhStdWeightNum inst h)

private def bh_isH0_3 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) : Bool :=
  match inst.kind h with | .h0_3 => true | _ => false

private def bh_isI0_3 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) : Bool :=
  match inst.kind h with | .i0_3 => true | _ => false

private def bh_isH0Plus {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) : Bool :=
  (inst.kind h).isH0Plus

private def bh_isQ {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) : Bool :=
  (inst.kind h).isQEdge

private def bh_isEi {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (i : Fin k) (h : Fin M) : Bool :=
  inst.kind h == .qEdge i

private def bh_isT0_3 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) : Bool :=
  match inst.kind h with | .i0_3 | .qEdge _ => true | _ => false

private theorem bh_deg_t0_eq {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) :
    listSum (List.finRange n') (fun v => inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) +
    (List.finRange M).countP (bh_isT0_3 inst) = L := by
  have h := inst.deg_t0_eq
  have hc : (List.finRange M).countP (bh_isT0_3 inst) =
      (List.finRange M).countP (fun h => match inst.kind h with | .i0_3 | .qEdge _ => true | _ => false) :=
    countP_congr _ (fun e _ => by unfold bh_isT0_3; cases inst.kind e <;> rfl)
  rw [hc]; exact h

private theorem bh_unused_t0_ge {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) :
    k - 2 ≤ listSum (List.finRange n') inst.b2FreeAt + (List.finRange M).countP (bh_isI0_3 inst) := by
  have h := inst.unused_t0_ge
  have hc : (List.finRange M).countP (bh_isI0_3 inst) =
      (List.finRange M).countP (fun h => match inst.kind h with | .i0_3 => true | _ => false) :=
    countP_congr _ (fun e _ => by unfold bh_isI0_3; cases inst.kind e <;> rfl)
  rw [hc]; exact h

private theorem bh_atomEdgeKind_beq_qEdge_iff {k : Nat} (a : AtomEdgeKind k) (i : Fin k) :
    (a == .qEdge i) = match a with | .qEdge j => j == i | _ => false := by
  cases a with
  | h0_3 =>
    cases h : (AtomEdgeKind.h0_3 == AtomEdgeKind.qEdge i)
    · rfl
    · exact absurd (beq_iff_eq.mp h) (fun hc => by cases hc)
  | h0_2 =>
    cases h : (AtomEdgeKind.h0_2 == AtomEdgeKind.qEdge i)
    · rfl
    · exact absurd (beq_iff_eq.mp h) (fun hc => by cases hc)
  | i0_3 =>
    cases h : (AtomEdgeKind.i0_3 == AtomEdgeKind.qEdge i)
    · rfl
    · exact absurd (beq_iff_eq.mp h) (fun hc => by cases hc)
  | qEdge j =>
    dsimp only
    cases hij : (j == i)
    · cases h : (AtomEdgeKind.qEdge j == AtomEdgeKind.qEdge i)
      · rfl
      · have heq := beq_iff_eq.mp h; injection heq with hji
        rw [hji, beq_self_eq_true] at hij; cases hij
    · rw [beq_iff_eq.mp hij, beq_self_eq_true]

private theorem bh_disj_H {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) :
    ∀ (i : Fin k) (h : Fin M), bh_isH0Plus inst h = true → bh_isEi inst i h = false := by
  intro i h hH
  unfold bh_isH0Plus at hH
  unfold bh_isEi
  rw [bh_atomEdgeKind_beq_qEdge_iff]
  cases hk : inst.kind h with
  | h0_3 | h0_2 | i0_3 => rfl
  | qEdge _ => rw [hk] at hH; cases hH

private theorem bh_disj_E {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) :
    ∀ (i j : Fin k), i ≠ j → ∀ h : Fin M, bh_isEi inst i h = true → bh_isEi inst j h = false := by
  intro i j hij h hi
  unfold bh_isEi at hi ⊢
  rw [bh_atomEdgeKind_beq_qEdge_iff] at hi ⊢
  cases hk : inst.kind h with
  | h0_3 | h0_2 | i0_3 => rfl
  | qEdge c =>
    rw [hk] at hi; dsimp only at hi ⊢
    have hci : c = i := beq_iff_eq.mp hi
    rw [hci]
    exact beq_eq_false_of_ne hij

private theorem bh_stdWeightNum_of_isEi {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    {i : Fin k} {h : Fin M} (hEi : bh_isEi inst i h = true) :
    bhStdWeightNum inst h = k := by
  unfold bh_isEi at hEi
  rw [bh_atomEdgeKind_beq_qEdge_iff] at hEi
  unfold bhStdWeightNum
  cases hk : inst.kind h with
  | h0_3 | h0_2 | i0_3 => rw [hk] at hEi; cases hEi
  | qEdge _ => rfl

private def bh_bTot {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  inst.bUsed v + inst.b2FreeAt v

private def bh_hv {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h => bh_isH0Plus inst h && inst.inc h v)

private def bh_c0v {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h => bh_isI0_3 inst h && inst.inc h v)

private theorem bh_inc_card_ge_two {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) :
    2 ≤ setCard (inst.inc h) := by
  have hc := inst.inc_card h
  cases hk : inst.kind h <;> rw [hk] at hc <;> dsimp only at hc <;> omega

private theorem bh_atomEdgeCrosses_singleton {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v : Fin n') (h : Fin M) :
    atomEdgeCrosses inst.inc inst.kind (fun x => x == v) h = inst.inc h v := by
  have hany_v : (List.finRange n').any (fun x => inst.inc h x && (x == v)) = inst.inc h v := by
    cases hvinc : inst.inc h v
    · cases ha : (List.finRange n').any (fun x => inst.inc h x && (x == v))
      · rfl
      · have ⟨x, _, hx⟩ := List.any_eq_true.mp ha
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hx
        rw [beq_iff_eq.mp h2, hvinc] at h1; cases h1
    · exact List.any_eq_true.mpr ⟨v, mem_finRange v, by rw [hvinc, beq_self_eq_true]; rfl⟩
  unfold atomEdgeCrosses
  cases inst.kind h with
  | i0_3 => exact hany_v
  | qEdge _ => exact hany_v
  | h0_3 | h0_2 =>
    rw [hany_v]
    cases hvinc : inst.inc h v
    · rfl
    · simp only [Bool.true_and]
      have ⟨x, y, hne, hx, hy⟩ := (setCard_ge_two_iff (inst.inc h)).mp (bh_inc_card_ge_two inst h)
      cases decEq x v with
      | isTrue hxv =>
        refine List.any_eq_true.mpr ⟨y, mem_finRange y, ?_⟩
        rw [hy, Bool.true_and, beq_eq_false_of_ne (fun hyv => hne (hxv.trans hyv.symm))]; rfl
      | isFalse hxv =>
        refine List.any_eq_true.mpr ⟨x, mem_finRange x, ?_⟩
        rw [hx, Bool.true_and, beq_eq_false_of_ne hxv]; rfl

private theorem bh_vertexDeg_decomp {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') :
    inst.vertexDeg v = bh_hv inst v + bh_bTot inst v + inst.totalQ v := by
  unfold ChildAtomInstance.vertexDeg atomCutSize
  have h1 : (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (fun x => x == v)) =
      bh_hv inst v + inst.totalQ v := by
    rw [countP_congr _ (fun h _ => bh_atomEdgeCrosses_singleton inst v h),
        countP_add_diff (fun h => inst.inc h v) (bh_isH0Plus inst)]
    have hA : (List.finRange M).countP (fun h => inst.inc h v && bh_isH0Plus inst h) = bh_hv inst v :=
      countP_congr _ (fun h _ => Bool.and_comm _ _)
    have hB : (List.finRange M).countP (fun h => inst.inc h v && !bh_isH0Plus inst h) = inst.totalQ v := by
      unfold ChildAtomInstance.totalQ bh_isH0Plus AtomEdgeKind.isH0Plus AtomEdgeKind.isQEdge
      apply countP_congr; intro h _
      cases inst.kind h <;> cases inst.inc h v <;> rfl
    rw [hA, hB]
  have h2 : listSum (List.finRange n') (fun x =>
        if x == v then inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x) else 0) =
      bh_bTot inst v := by
    rw [listSum_finRange_ite_beq]
    unfold bh_bTot ChildAtomInstance.bUsed; omega
  rw [h1, h2]; omega

private theorem bh_tight_vertex_TC {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hn' : 3 ≤ n') {v : Fin n'} (hdeg : inst.vertexDeg v = L) :
    2 * bh_bTot inst v + inst.totalQ v + bh_c0v inst v ≤ L - 1 := by
  let Z : Fin n' → Bool := fun x => x != v
  have hZcard : setCard Z = n' - 1 := countP_finRange_ne v
  have hcutZ : L + 1 ≤ atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt Z :=
    inst.tight_cut_free Z (by omega) (by omega)
  have hEdgeId : (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (fun x => x == v)) +
      (List.finRange M).countP (bh_isT0_3 inst) =
      (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind Z) + (inst.totalQ v + bh_c0v inst v) := by
    have hcv_c0 : inst.totalQ v + bh_c0v inst v =
        (List.finRange M).countP (fun h => bh_isT0_3 inst h && inst.inc h v) := by
      unfold ChildAtomInstance.totalQ bh_c0v bh_isI0_3 bh_isT0_3 AtomEdgeKind.isQEdge
      rw [← bh_sumFin_b2n, ← bh_sumFin_b2n, ← bh_sumFin_b2n, ← sumFin_add]
      apply sumFin_congr; intro h
      cases inst.kind h <;> cases inst.inc h v <;> rfl
    rw [hcv_c0, ← bh_sumFin_b2n, ← bh_sumFin_b2n, ← bh_sumFin_b2n, ← bh_sumFin_b2n,
        ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro h
    rw [bh_atomEdgeCrosses_singleton inst v h]
    have hZ_cross : atomEdgeCrosses inst.inc inst.kind Z h =
        match inst.kind h with
        | .h0_3 | .h0_2 => inst.inc h v
        | .i0_3 | .qEdge _ => true := by
      have hhas_other : (List.finRange n').any (fun x => inst.inc h x && (x != v)) = true := by
        have ⟨x, y, hne, hx, hy⟩ := (setCard_ge_two_iff (inst.inc h)).mp (bh_inc_card_ge_two inst h)
        cases decEq x v with
        | isTrue hxv =>
          refine List.any_eq_true.mpr ⟨y, mem_finRange y, ?_⟩
          rw [hy, bne_eq_true_of_ne (fun hyv => hne (hxv.trans hyv.symm))]; rfl
        | isFalse hxv =>
          refine List.any_eq_true.mpr ⟨x, mem_finRange x, ?_⟩
          rw [hx, bne_eq_true_of_ne hxv]; rfl
      have hnotZ : (List.finRange n').any (fun y => inst.inc h y && !Z y) = inst.inc h v := by
        have hcongr : (List.finRange n').any (fun y => inst.inc h y && !Z y) =
            (List.finRange n').any (fun y => inst.inc h y && (y == v)) := by
          have haux : ∀ l : List (Fin n'),
              l.any (fun y => inst.inc h y && !(y != v)) =
              l.any (fun y => inst.inc h y && (y == v)) := by
            intro l; induction l with
            | nil => rfl
            | cons a t ih =>
              simp only [List.any_cons, ih]
              unfold bne
              cases (a == v) <;> rfl
          exact haux (List.finRange n')
        rw [hcongr]
        cases hvinc : inst.inc h v
        · cases ha : (List.finRange n').any (fun y => inst.inc h y && (y == v))
          · rfl
          · have ⟨y, _, hy⟩ := List.any_eq_true.mp ha
            have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hy
            rw [beq_iff_eq.mp h2, hvinc] at h1; cases h1
        · exact List.any_eq_true.mpr ⟨v, mem_finRange v, by rw [hvinc, beq_self_eq_true]; rfl⟩
      unfold atomEdgeCrosses
      cases inst.kind h
      · rw [show (List.finRange n').any (fun x => inst.inc h x && Z x) = true from hhas_other,
            Bool.true_and, hnotZ]
      · rw [show (List.finRange n').any (fun x => inst.inc h x && Z x) = true from hhas_other,
            Bool.true_and, hnotZ]
      · exact hhas_other
      · exact hhas_other
    rw [hZ_cross]
    unfold bh_isT0_3
    cases inst.kind h <;> cases inst.inc h v <;> rfl
  have hVertId :
      listSum (List.finRange n') (fun x =>
        if x == v then inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x) else 0) +
      listSum (List.finRange n') (fun x =>
        inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x)) =
      listSum (List.finRange n') (fun x =>
        if Z x then inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x) else 0) +
      2 * bh_bTot inst v := by
    have h1 : listSum (List.finRange n') (fun x =>
          if x == v then inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x) else 0) =
        bh_bTot inst v := by
      rw [listSum_finRange_ite_beq]; unfold bh_bTot ChildAtomInstance.bUsed; omega
    have hsplit : listSum (List.finRange n') (fun x =>
          inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x)) =
        listSum (List.finRange n') (fun x =>
          if Z x then inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x) else 0) +
        bh_bTot inst v := by
      rw [← h1, ← listSum_add]
      apply listSum_congr; intro x _
      unfold Z bne
      cases (x == v) <;> simp
    omega
  have hdeg_t0 := bh_deg_t0_eq inst
  unfold ChildAtomInstance.vertexDeg atomCutSize at hdeg
  dsimp only at hdeg
  unfold atomCutSize at hcutZ
  omega

private theorem bh_global_balance_star0 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) :
    sumFin n' (fun v => inst.bUsed v) + bhCtot inst ≤ L - (k - 2) := by
  have ht0 := bh_deg_t0_eq inst
  have hun := bh_unused_t0_ge inst
  have h1 : listSum (List.finRange n') (fun v => inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) =
      listSum (List.finRange n') inst.b2FreeAt + sumFin n' (fun v => inst.bUsed v) := by
    rw [listSum_add, bh_sumFin_eq_listSum]; rfl
  have h2 : (List.finRange M).countP (bh_isT0_3 inst) =
      (List.finRange M).countP (bh_isI0_3 inst) + bhCtot inst := by
    unfold bh_isT0_3 bh_isI0_3 bhCtot AtomEdgeKind.isQEdge
    rw [← bh_sumFin_b2n, ← bh_sumFin_b2n, ← bh_sumFin_b2n, ← sumFin_add]
    apply sumFin_congr; intro h
    cases inst.kind h <;> rfl
  omega

private theorem bh_color_sum_eq_global {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) :
    sumFin k (fun i => sumFin n' (fun v => inst.b2UsedAt i v) + (List.finRange M).countP (bh_isEi inst i)) =
    sumFin n' (fun v => inst.bUsed v) + bhCtot inst := by
  rw [sumFin_add]
  have h1 : sumFin k (fun i => sumFin n' (fun v => inst.b2UsedAt i v)) =
      sumFin n' (fun v => inst.bUsed v) := by
    rw [bh_sumFin_eq_listSum, bh_sumFin_eq_listSum]
    have hcongr : listSum (List.finRange k) (fun i => sumFin n' (fun v => inst.b2UsedAt i v)) =
        listSum (List.finRange k) (fun i => listSum (List.finRange n') (fun v => inst.b2UsedAt i v)) :=
      listSum_congr _ (fun i _ => bh_sumFin_eq_listSum _)
    rw [hcongr, listSum_swap]; rfl
  have h2 : sumFin k (fun i => (List.finRange M).countP (bh_isEi inst i)) = bhCtot inst := by
    unfold bhCtot bh_isEi
    rw [bh_sumFin_eq_listSum]
    have hcongr : listSum (List.finRange k) (fun i => (List.finRange M).countP (fun h => inst.kind h == .qEdge i)) =
        listSum (List.finRange k) (fun i => listSum (List.finRange M) (fun h => b2n (inst.kind h == .qEdge i))) :=
      listSum_congr _ (fun i _ => (listSum_b2n _ _).symm)
    rw [hcongr, listSum_swap, ← listSum_b2n]
    apply listSum_congr; intro h _
    rw [listSum_b2n]
    cases hk : inst.kind h with
    | h0_3 | h0_2 | i0_3 =>
      simp only [AtomEdgeKind.isQEdge, b2n, Bool.false_eq_true, ↓reduceIte]
      exact countP_eq_zero_of_false _ (fun i => bh_atomEdgeKind_beq_qEdge_iff _ i) _
    | qEdge j =>
      simp only [AtomEdgeKind.isQEdge, b2n, ↓reduceIte]
      have hbeq : (List.finRange k).countP (fun i => AtomEdgeKind.qEdge j == AtomEdgeKind.qEdge i) =
          (List.finRange k).countP (fun i => i == j) := by
        apply countP_congr; intro i _
        rw [bh_atomEdgeKind_beq_qEdge_iff]; dsimp only
        cases hij : (i == j)
        · cases hji : (j == i)
          · rfl
          · rw [beq_iff_eq.mp hji, beq_self_eq_true] at hij; cases hij
        · rw [beq_iff_eq.mp hij, beq_self_eq_true]
      rw [hbeq, countP_finRange_beq]
  rw [h1, h2]

private def bh_cutSumH0Plus {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (p : Fin n' → Fin n') : Nat :=
  sumFin n' (fun c => if bh_isPartRep p c then
    (List.finRange M).countP (fun h => bh_isH0Plus inst h && bh_hyperCut inst.inc (bh_partOf p c) h) else 0)

private def bh_cutSumH0PlusSkip {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (p : Fin n' → Fin n') (c1 : Fin n') : Nat :=
  sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
    (List.finRange M).countP (fun h => bh_isH0Plus inst h && bh_hyperCut inst.inc (bh_partOf p c) h) else 0)

private theorem bh_cutSumH0Plus_eq_partsHit {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (p : Fin n' → Fin n') :
    bh_cutSumH0Plus inst p =
    sumFin M (fun h => if bh_isH0Plus inst h && crossesPart inst.inc p h then bh_partsHit inst.inc p h else 0) := by
  unfold bh_cutSumH0Plus
  rw [bh_sumFin_eq_listSum, bh_sumFin_eq_listSum]
  have h1 : listSum (List.finRange n') (fun c => if bh_isPartRep p c then
        (List.finRange M).countP (fun h => bh_isH0Plus inst h && bh_hyperCut inst.inc (bh_partOf p c) h) else 0) =
      listSum (List.finRange n') (fun c => listSum (List.finRange M) (fun h =>
        if bh_isPartRep p c then b2n (bh_isH0Plus inst h && bh_hyperCut inst.inc (bh_partOf p c) h) else 0)) := by
    apply listSum_congr; intro c _
    cases bh_isPartRep p c
    · exact (listSum_zero _).symm
    · exact (listSum_b2n _ _).symm
  rw [h1, listSum_swap]
  apply listSum_congr; intro h _
  cases hH : bh_isH0Plus inst h
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact Eq.trans (listSum_congr (g := fun _ => 0) _ (fun c _ => by cases bh_isPartRep p c <;> rfl)) (listSum_zero _)
  · simp only [Bool.true_and]
    rw [← bh_sumFin_eq_listSum, bh_sum_hyperCut_parts]

private theorem bh_cut_identity_star_ge2 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    {p : Fin n' → Fin n'} (hq : 2 ≤ numParts p) :
    (numParts p - 1) * L ≤ bh_cutSumH0Plus inst p + eCross1 inst.inc (bh_isQ inst) p := by
  have hVert : sumFin n' (fun c => if bh_isPartRep p c then
        listSum (List.finRange n') (fun v =>
          if bh_partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)
        else 0) =
      listSum (List.finRange n') (fun v =>
        inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) := by
    rw [bh_sumFin_eq_listSum]
    have h1 : listSum (List.finRange n') (fun c => if bh_isPartRep p c then
          listSum (List.finRange n') (fun v =>
            if bh_partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)
          else 0) =
        listSum (List.finRange n') (fun c => listSum (List.finRange n') (fun v =>
          if bh_isPartRep p c && bh_partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)) := by
      apply listSum_congr; intro c _
      cases bh_isPartRep p c
      · exact (listSum_zero _).symm
      · apply listSum_congr; intro v _; simp
    rw [h1, listSum_swap]
    apply listSum_congr; intro v _
    have hcongr : listSum (List.finRange n') (fun c =>
          if bh_isPartRep p c && bh_partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) =
        listSum (List.finRange n') (fun c =>
          if c == p v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) := by
      apply listSum_congr; intro c _
      cases hc : (c == p v)
      · have hpf : bh_partOf p c v = false := by
          unfold bh_partOf
          cases h' : (p v == c)
          · rfl
          · rw [(beq_iff_eq.mp h').symm, beq_self_eq_true] at hc; cases hc
        rw [hpf, Bool.and_false]
      · rw [beq_iff_eq.mp hc]
        have hrep : bh_isPartRep p (p v) = true :=
          List.any_eq_true.mpr ⟨v, mem_finRange v, beq_self_eq_true _⟩
        have hpt : bh_partOf p (p v) v = true := beq_self_eq_true _
        rw [hrep, hpt]; rfl
    rw [hcongr, listSum_finRange_ite_beq]
  have hAtomSplit : sumFin n' (fun c => if bh_isPartRep p c then
        atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (bh_partOf p c) else 0) =
      sumFin M (fun h => sumFin n' (fun c => if bh_isPartRep p c then
        b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0)) +
      listSum (List.finRange n') (fun v =>
        inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) := by
    rw [← hVert]
    have hsplit : sumFin n' (fun c => if bh_isPartRep p c then
          atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (bh_partOf p c) else 0) =
        sumFin n' (fun c => if bh_isPartRep p c then
          (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c)) else 0) +
        sumFin n' (fun c => if bh_isPartRep p c then
          listSum (List.finRange n') (fun v =>
            if bh_partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) else 0) := by
      rw [← sumFin_add]; apply sumFin_congr; intro c; unfold atomCutSize; cases bh_isPartRep p c <;> simp
    rw [hsplit]
    have hswap : sumFin n' (fun c => if bh_isPartRep p c then
          (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c)) else 0) =
        sumFin M (fun h => sumFin n' (fun c => if bh_isPartRep p c then
          b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0)) := by
      rw [bh_sumFin_eq_listSum, bh_sumFin_eq_listSum]
      have h1 : listSum (List.finRange n') (fun c => if bh_isPartRep p c then
            (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c)) else 0) =
          listSum (List.finRange n') (fun c => listSum (List.finRange M) (fun h =>
            if bh_isPartRep p c then b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0)) := by
        apply listSum_congr; intro c _
        cases bh_isPartRep p c
        · exact (listSum_zero _).symm
        · exact (listSum_b2n _ _).symm
      rw [h1, listSum_swap]
      exact listSum_congr _ (fun h _ => (bh_sumFin_eq_listSum _).symm)
    rw [hswap]
  have hEdgeSum :
      sumFin M (fun h => sumFin n' (fun c => if bh_isPartRep p c then
        b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0)) ≤
      bh_cutSumH0Plus inst p +
      (List.finRange M).countP (bh_isT0_3 inst) +
      eCross1 inst.inc (bh_isQ inst) p := by
    rw [bh_cutSumH0Plus_eq_partsHit]
    unfold eCross1
    rw [← bh_sumFin_b2n, ← bh_sumFin_b2n, ← sumFin_add, ← sumFin_add]
    apply sumFin_le; intro h
    have hhit_rep : sumFin n' (fun c => if bh_isPartRep p c then
          b2n ((List.finRange n').any (fun x => inst.inc h x && (p x == c))) else 0) =
        bh_partsHit inst.inc p h := by
      unfold bh_partsHit; rw [← bh_sumFin_b2n]
      apply sumFin_congr; intro c
      cases ha : (List.finRange n').any (fun x => inst.inc h x && (p x == c))
      · cases bh_isPartRep p c <;> rfl
      · have ⟨x, hx, hxp⟩ := List.any_eq_true.mp ha
        have hrep : bh_isPartRep p c = true :=
          List.any_eq_true.mpr ⟨x, hx, (Bool.and_eq_true_iff.mp hxp).2⟩
        rw [hrep]; rfl
    have hcard := inst.inc_card h
    cases hk : inst.kind h with
    | h0_3 | h0_2 =>
      have hH : bh_isH0Plus inst h = true := by unfold bh_isH0Plus; rw [hk]; rfl
      have hQ : bh_isQ inst h = false := by unfold bh_isQ; rw [hk]; rfl
      have hT : bh_isT0_3 inst h = false := by unfold bh_isT0_3; rw [hk]
      have hcongr : sumFin n' (fun c => if bh_isPartRep p c then
            b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0) =
          sumFin n' (fun c => if bh_isPartRep p c then
            b2n (bh_hyperCut inst.inc (bh_partOf p c) h) else 0) :=
        sumFin_congr (fun c => by unfold atomEdgeCrosses bh_hyperCut; rw [hk])
      rw [hcongr, bh_sum_hyperCut_parts, hH, hQ, hT]; simp [b2n]
    | i0_3 =>
      rw [hk] at hcard; dsimp only at hcard
      have hp2 := bh_partsHit_two_of_card_two (p := p) hcard
      have hH : bh_isH0Plus inst h = true := by unfold bh_isH0Plus; rw [hk]; rfl
      have hQ : bh_isQ inst h = false := by unfold bh_isQ; rw [hk]; rfl
      have hT : bh_isT0_3 inst h = true := by unfold bh_isT0_3; rw [hk]
      have hcongr : sumFin n' (fun c => if bh_isPartRep p c then
            b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0) =
          bh_partsHit inst.inc p h := by
        rw [← hhit_rep]
        exact sumFin_congr (fun c => by unfold atomEdgeCrosses bh_partOf; rw [hk])
      rw [hcongr, hH, hQ, hT, Bool.true_and, Bool.false_and, hp2]
      cases crossesPart inst.inc p h <;> simp [b2n]
    | qEdge _ =>
      rw [hk] at hcard; dsimp only at hcard
      have hp2 := bh_partsHit_two_of_card_two (p := p) hcard
      have hH : bh_isH0Plus inst h = false := by unfold bh_isH0Plus; rw [hk]; rfl
      have hQ : bh_isQ inst h = true := by unfold bh_isQ; rw [hk]; rfl
      have hT : bh_isT0_3 inst h = true := by unfold bh_isT0_3; rw [hk]
      have hcongr : sumFin n' (fun c => if bh_isPartRep p c then
            b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0) =
          bh_partsHit inst.inc p h := by
        rw [← hhit_rep]
        exact sumFin_congr (fun c => by unfold atomEdgeCrosses bh_partOf; rw [hk])
      rw [hcongr, hH, hQ, hT, Bool.false_and, Bool.true_and, hp2]
      cases crossesPart inst.inc p h <;> simp [b2n]
  have hsum_ge : numParts p * L ≤ sumFin n' (fun c => if bh_isPartRep p c then
      atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (bh_partOf p c) else 0) := by
    have h1 : numParts p * L = sumFin n' (fun c => if bh_isPartRep p c then L else 0) := by
      rw [bh_sumFin_eq_listSum, bh_listSum_ite_const, Nat.mul_comm]; rfl
    rw [h1]
    apply sumFin_le; intro c
    cases hrep : bh_isPartRep p c
    · exact Nat.le_refl 0
    · simp only [↓reduceIte]
      exact inst.cut_ge (bh_partOf p c) (bh_part_nonempty_of_rep hrep)
  have ht0 := bh_deg_t0_eq inst
  have hmul : (numParts p - 1) * L + L = numParts p * L := by
    calc (numParts p - 1) * L + L = (numParts p - 1) * L + 1 * L := by rw [Nat.one_mul]
      _ = ((numParts p - 1) + 1) * L := (Nat.add_mul _ _ _).symm
      _ = numParts p * L := by congr 1; omega
  omega

private theorem bh_cut_identity_star_star {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    {p : Fin n' → Fin n'} (hq : 2 ≤ numParts p) (v1 : Fin n') :
    (numParts p - 2) * L + bh_bTot inst v1 ≤
      bh_cutSumH0PlusSkip inst p (p v1) +
      eCross1 inst.inc (fun h => bh_isQ inst h && !inst.inc h v1) p := by
  let c1 : Fin n' := p v1
  have hc1_rep : bh_isPartRep p c1 = true :=
    List.any_eq_true.mpr ⟨v1, mem_finRange v1, beq_self_eq_true _⟩
  have hskip_count : (List.finRange n').countP (fun c => bh_isPartRep p c && (c != c1)) = numParts p - 1 := by
    have hrem := countP_remove_one (bh_isPartRep p) (noDup_finRange n') (mem_finRange c1)
    have hcongr : (List.finRange n').countP (fun c => bh_isPartRep p c && (c != c1)) =
        (List.finRange n').countP (fun c => (c != c1) && bh_isPartRep p c) :=
      countP_congr _ (fun c _ => Bool.and_comm _ _)
    rw [← hcongr, hc1_rep] at hrem
    change (List.finRange n').countP (fun c => bh_isPartRep p c && (c != c1)) + 1 = numParts p at hrem
    omega
  have hLHS_ge : (numParts p - 1) * L ≤ sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
      atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (bh_partOf p c) else 0) := by
    have h1 : (numParts p - 1) * L = sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then L else 0) := by
      rw [bh_sumFin_eq_listSum, bh_listSum_ite_const, hskip_count, Nat.mul_comm]
    rw [h1]
    apply sumFin_le; intro c
    cases hc : (bh_isPartRep p c && (c != c1))
    · exact Nat.le_refl 0
    · simp only [↓reduceIte]
      exact inst.cut_ge (bh_partOf p c) (bh_part_nonempty_of_rep (Bool.and_eq_true_iff.mp hc).1)
  have hVert_le : sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
        listSum (List.finRange n') (fun v =>
          if bh_partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)
        else 0) + bh_bTot inst v1 ≤
      listSum (List.finRange n') (fun v =>
        inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) := by
    have hswap : sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
          listSum (List.finRange n') (fun v =>
            if bh_partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)
          else 0) =
        listSum (List.finRange n') (fun v =>
          if p v != c1 then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) := by
      rw [bh_sumFin_eq_listSum]
      have h1 : listSum (List.finRange n') (fun c => if bh_isPartRep p c && (c != c1) then
            listSum (List.finRange n') (fun v =>
              if bh_partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)
            else 0) =
          listSum (List.finRange n') (fun c => listSum (List.finRange n') (fun v =>
            if bh_isPartRep p c && (c != c1) && bh_partOf p c v then
              inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)) := by
        apply listSum_congr; intro c _
        cases (bh_isPartRep p c && (c != c1))
        · exact (listSum_zero _).symm
        · apply listSum_congr; intro v _; simp
      rw [h1, listSum_swap]
      apply listSum_congr; intro v _
      have hcongr : listSum (List.finRange n') (fun c =>
            if bh_isPartRep p c && (c != c1) && bh_partOf p c v then
              inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) =
          listSum (List.finRange n') (fun c =>
            if c == p v then
              (if p v != c1 then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)
            else 0) := by
        apply listSum_congr; intro c _
        cases hc : (c == p v)
        · have hpf : bh_partOf p c v = false := by
            unfold bh_partOf
            cases h' : (p v == c)
            · rfl
            · rw [(beq_iff_eq.mp h').symm, beq_self_eq_true] at hc; cases hc
          rw [hpf, Bool.and_false]; rfl
        · rw [beq_iff_eq.mp hc]
          have hrep : bh_isPartRep p (p v) = true :=
            List.any_eq_true.mpr ⟨v, mem_finRange v, beq_self_eq_true _⟩
          have hpt : bh_partOf p (p v) v = true := beq_self_eq_true _
          rw [hrep, hpt, Bool.true_and, Bool.and_true]; rfl
      rw [hcongr, listSum_finRange_ite_beq]
    rw [hswap]
    have hbv1 : bh_bTot inst v1 = listSum (List.finRange n') (fun v =>
        if v == v1 then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) := by
      rw [listSum_finRange_ite_beq]; unfold bh_bTot ChildAtomInstance.bUsed; omega
    rw [hbv1, ← listSum_add]
    apply listSum_le; intro v _
    cases hv1 : (v == v1)
    · cases (p v != c1) <;> simp
    · rw [beq_iff_eq.mp hv1]
      have hpc : (p v1 != c1) = false := by unfold c1; simp
      rw [hpc]; simp
  have hEdge_le :
      sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
        (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c)) else 0) ≤
      bh_cutSumH0PlusSkip inst p c1 +
      (List.finRange M).countP (bh_isT0_3 inst) +
      eCross1 inst.inc (fun h => bh_isQ inst h && !inst.inc h v1) p := by
    have hswapL : sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
          (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c)) else 0) =
        sumFin M (fun h => sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
          b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0)) := by
      rw [bh_sumFin_eq_listSum, bh_sumFin_eq_listSum]
      have h1 : listSum (List.finRange n') (fun c => if bh_isPartRep p c && (c != c1) then
            (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c)) else 0) =
          listSum (List.finRange n') (fun c => listSum (List.finRange M) (fun h =>
            if bh_isPartRep p c && (c != c1) then b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0)) := by
        apply listSum_congr; intro c _
        cases (bh_isPartRep p c && (c != c1))
        · exact (listSum_zero _).symm
        · exact (listSum_b2n _ _).symm
      rw [h1, listSum_swap]
      exact listSum_congr _ (fun h _ => (bh_sumFin_eq_listSum _).symm)
    have hswapR : bh_cutSumH0PlusSkip inst p c1 =
        sumFin M (fun h => sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
          b2n (bh_isH0Plus inst h && bh_hyperCut inst.inc (bh_partOf p c) h) else 0)) := by
      unfold bh_cutSumH0PlusSkip
      rw [bh_sumFin_eq_listSum, bh_sumFin_eq_listSum]
      have h1 : listSum (List.finRange n') (fun c => if bh_isPartRep p c && (c != c1) then
            (List.finRange M).countP (fun h => bh_isH0Plus inst h && bh_hyperCut inst.inc (bh_partOf p c) h) else 0) =
          listSum (List.finRange n') (fun c => listSum (List.finRange M) (fun h =>
            if bh_isPartRep p c && (c != c1) then b2n (bh_isH0Plus inst h && bh_hyperCut inst.inc (bh_partOf p c) h) else 0)) := by
        apply listSum_congr; intro c _
        cases (bh_isPartRep p c && (c != c1))
        · exact (listSum_zero _).symm
        · exact (listSum_b2n _ _).symm
      rw [h1, listSum_swap]
      exact listSum_congr _ (fun h _ => (bh_sumFin_eq_listSum _).symm)
    rw [hswapL, hswapR]
    unfold eCross1
    rw [← bh_sumFin_b2n, ← bh_sumFin_b2n, ← sumFin_add, ← sumFin_add]
    apply sumFin_le; intro h
    have hcard := inst.inc_card h
    cases hk : inst.kind h with
    | h0_3 | h0_2 =>
      have hH : bh_isH0Plus inst h = true := by unfold bh_isH0Plus; rw [hk]; rfl
      have hcongr : sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
            b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0) =
          sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
            b2n (bh_isH0Plus inst h && bh_hyperCut inst.inc (bh_partOf p c) h) else 0) :=
        sumFin_congr (fun c => by unfold atomEdgeCrosses bh_hyperCut; rw [hk, hH, Bool.true_and])
      rw [hcongr]; omega
    | i0_3 =>
      rw [hk] at hcard; dsimp only at hcard
      have hH : bh_isH0Plus inst h = true := by unfold bh_isH0Plus; rw [hk]; rfl
      have hT : bh_isT0_3 inst h = true := by unfold bh_isT0_3; rw [hk]
      have hle_parts : sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
            b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0) ≤
          bh_partsHit inst.inc p h := by
        unfold bh_partsHit; rw [← bh_sumFin_b2n]
        apply sumFin_le; intro c
        unfold atomEdgeCrosses bh_partOf; rw [hk]
        cases (bh_isPartRep p c && (c != c1))
        · exact Nat.zero_le _
        · exact Nat.le_refl _
      have hp2 := bh_partsHit_two_of_card_two (p := p) hcard
      cases hcr : crossesPart inst.inc p h
      · rw [hcr] at hp2; simp at hp2
        rw [hT]
        have hb1 : b2n true = 1 := rfl
        omega
      · have hge2 : 2 ≤ bh_partsHit inst.inc p h := (bh_crossesPart_iff_two_le_partsHit inst.inc p h).mp hcr
        have ⟨ca, cb, hneab, hca, hcb⟩ := (setCard_ge_two_iff _).mp hge2
        have hcut_eq : sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
              b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0) =
            sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
              b2n (bh_isH0Plus inst h && bh_hyperCut inst.inc (bh_partOf p c) h) else 0) := by
          apply sumFin_congr; intro c
          cases hc : (bh_isPartRep p c && (c != c1))
          · rfl
          · simp only [↓reduceIte, hH, Bool.true_and]
            unfold atomEdgeCrosses bh_hyperCut bh_partOf; rw [hk]
            cases hhit : (List.finRange n').any (fun x => inst.inc h x && (p x == c))
            · rfl
            · simp only [Bool.true_and]
              have hout : (List.finRange n').any (fun y => inst.inc h y && !(p y == c)) = true := by
                cases decEq c ca with
                | isTrue heq =>
                  have ⟨y, hy, hyp⟩ := List.any_eq_true.mp hcb
                  have ⟨hincy, hpy⟩ := Bool.and_eq_true_iff.mp hyp
                  refine List.any_eq_true.mpr ⟨y, hy, ?_⟩
                  rw [hincy, Bool.true_and,
                      beq_eq_false_of_ne (fun h' => hneab.symm (heq.symm.trans (h'.symm.trans (beq_iff_eq.mp hpy))).symm)]; rfl
                | isFalse hnea =>
                  have ⟨y, hy, hyp⟩ := List.any_eq_true.mp hca
                  have ⟨hincy, hpy⟩ := Bool.and_eq_true_iff.mp hyp
                  refine List.any_eq_true.mpr ⟨y, hy, ?_⟩
                  rw [hincy, Bool.true_and,
                      beq_eq_false_of_ne (fun h' => hnea (h'.symm.trans (beq_iff_eq.mp hpy)))]; rfl
              rw [hout]
        rw [hcut_eq]; omega
    | qEdge _ =>
      rw [hk] at hcard; dsimp only at hcard
      have hQ : bh_isQ inst h = true := by unfold bh_isQ; rw [hk]; rfl
      have hT : bh_isT0_3 inst h = true := by unfold bh_isT0_3; rw [hk]
      let a := sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
          b2n (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c) h) else 0)
      have ha_eq : a = (List.finRange n').countP (fun c =>
          bh_isPartRep p c && (c != c1) && (List.finRange n').any (fun x => inst.inc h x && (p x == c))) := by
        unfold a; rw [← bh_sumFin_b2n]
        apply sumFin_congr; intro c
        unfold atomEdgeCrosses bh_partOf; rw [hk]
        cases (bh_isPartRep p c && (c != c1)) <;> rfl
      have ha_le2 : a ≤ 2 := by
        have hle : a ≤ bh_partsHit inst.inc p h := by
          rw [ha_eq]; unfold bh_partsHit
          exact countP_le_of_imp _ _ (fun c hc => (Bool.and_eq_true_iff.mp hc).2) _
        have h2 := bh_partsHit_le_card inst.inc p h
        omega
      cases Nat.lt_or_ge a 2 with
      | inl hlt2 =>
        rw [hT]
        change a ≤ _ + b2n true + _
        have hb1 : b2n true = 1 := rfl
        omega
      | inr hge2 =>
        have ha2 : a = 2 := by omega
        have ⟨ca, cb, hneab, hca, hcb⟩ := (setCard_ge_two_iff _).mp (ha_eq ▸ hge2)
        have hca_ne1 : ca ≠ c1 := fun heq => by
          have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hca).1).2
          rw [heq] at this; simp at this
        have hcb_ne1 : cb ≠ c1 := fun heq => by
          have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcb).1).2
          rw [heq] at this; simp at this
        have hca_hit := (Bool.and_eq_true_iff.mp hca).2
        have hcb_hit := (Bool.and_eq_true_iff.mp hcb).2
        have hcrT : crossesPart inst.inc p h = true :=
          (bh_crossesPart_iff_two_le_partsHit inst.inc p h).mpr
            ((setCard_ge_two_iff _).mpr ⟨ca, cb, hneab, hca_hit, hcb_hit⟩)
        have hnoV1 : inst.inc h v1 = false := by
          cases hv1 : inst.inc h v1
          · rfl
          · exfalso
            have hc1_hit : (List.finRange n').any (fun x => inst.inc h x && (p x == c1)) = true :=
              List.any_eq_true.mpr ⟨v1, mem_finRange v1, by rw [hv1, beq_self_eq_true]; rfl⟩
            have hrem := countP_remove_two
              (fun c => (List.finRange n').any (fun x => inst.inc h x && (p x == c)))
              (noDup_finRange n') (mem_finRange ca) (mem_finRange cb) hneab
            have hpos_rem : 1 ≤ (List.finRange n').countP (fun c =>
                ((c != ca) && (c != cb)) &&
                (List.finRange n').any (fun x => inst.inc h x && (p x == c))) :=
              (countP_pos_iff _ _).mpr ⟨c1, mem_finRange c1, by
                rw [bne_eq_true_of_ne hca_ne1.symm, bne_eq_true_of_ne hcb_ne1.symm, hc1_hit]; rfl⟩
            rw [hca_hit, hcb_hit] at hrem
            have hle2 : bh_partsHit inst.inc p h ≤ 2 := hcard ▸ bh_partsHit_le_card inst.inc p h
            unfold bh_partsHit at hle2
            unfold b2n at hrem; simp at hrem
            omega
        rw [hT]
        change a ≤ _ + b2n true + b2n ((bh_isQ inst h && !inst.inc h v1) && crossesPart inst.inc p h)
        rw [hQ, hnoV1, hcrT]
        have hb1 : b2n true = 1 := rfl
        have hb1' : b2n ((true && !false) && true) = 1 := rfl
        omega
  have hLHS_split : sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
        atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (bh_partOf p c) else 0) =
      sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
        (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (bh_partOf p c)) else 0) +
      sumFin n' (fun c => if bh_isPartRep p c && (c != c1) then
        listSum (List.finRange n') (fun v =>
          if bh_partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) else 0) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro c; unfold atomCutSize; cases (bh_isPartRep p c && (c != c1)) <;> simp
  have ht0 := bh_deg_t0_eq inst
  have hmul : (numParts p - 2) * L + L = (numParts p - 1) * L := by
    calc (numParts p - 2) * L + L = (numParts p - 2) * L + 1 * L := by rw [Nat.one_mul]
      _ = ((numParts p - 2) + 1) * L := (Nat.add_mul _ _ _).symm
      _ = (numParts p - 1) * L := by congr 1; omega
  change (numParts p - 2) * L + bh_bTot inst v1 ≤
    bh_cutSumH0PlusSkip inst p c1 + eCross1 inst.inc (fun h => bh_isQ inst h && !inst.inc h v1) p
  omega

/-! ## 3. Vertex-Deletion Partition Lifting & Full Rank / Deficit of `\widetilde{M}_{v_1}` (Step 5.2.1) -/

private def bh_unskipVert {n' : Nat} (v1 : Fin n') (x : Fin n') (hx : x ≠ v1) : Fin (n' - 1) :=
  if h : x.val < v1.val then ⟨x.val, by have := v1.isLt; omega⟩
  else ⟨x.val - 1, by
    have := x.isLt; have := v1.isLt
    have hne : x.val ≠ v1.val := fun e => hx (Fin.ext e)
    omega⟩

private theorem bh_skipVert_unskipVert {n' : Nat} (v1 x : Fin n') (hx : x ≠ v1) :
    skipVert v1 (bh_unskipVert v1 x hx) = x := by
  unfold skipVert bh_unskipVert
  split
  · exact Fin.ext rfl
  · next hge =>
    split
    · next hlt =>
      dsimp only at hlt
      have hne : x.val ≠ v1.val := fun e => hx (Fin.ext e)
      omega
    · exact Fin.ext (by
        dsimp only
        have hne : x.val ≠ v1.val := fun e => hx (Fin.ext e)
        omega)

private theorem bh_unskipVert_skipVert {n' : Nat} (v1 : Fin n') (w : Fin (n' - 1)) :
    bh_unskipVert v1 (skipVert v1 w) (skipVert_ne v1 w) = w :=
  skipVert_inj v1 (bh_skipVert_unskipVert v1 (skipVert v1 w) (skipVert_ne v1 w))

private theorem bh_card_incDropV1 {n' m : Nat} (hn' : 2 ≤ n') (v1 : Fin n')
    (inc : Fin m → Fin n' → Bool) (h : Fin m) :
    setCard (incDropV1 v1 inc h) + b2n (inc h v1) = setCard (inc h) := by
  have hrem := countP_remove_one (inc h) (noDup_finRange n') (mem_finRange v1)
  have hbij : setCard (incDropV1 v1 inc h) =
      (List.finRange n').countP (fun x => (x != v1) && inc h x) := by
    apply Nat.le_antisymm
    · unfold setCard
      apply countP_le_of_inj_map (List.finRange (n' - 1)) (List.finRange n') _ _
        (skipVert v1) (noDup_finRange (n' - 1))
      · intro _ _ _; exact mem_finRange _
      · intro w _ hw
        unfold incDropV1 at hw
        rw [bne_eq_true_of_ne (skipVert_ne v1 w), hw]; rfl
      · intro w1 _ w2 _ _ _ heq; exact skipVert_inj v1 heq
    · unfold setCard
      let f : Fin n' → Fin (n' - 1) := fun x =>
        if hx : x = v1 then ⟨0, by omega⟩ else bh_unskipVert v1 x hx
      apply countP_le_of_inj_map (List.finRange n') (List.finRange (n' - 1)) _ _
        f (noDup_finRange n')
      · intro _ _ _; exact mem_finRange _
      · intro x _ hx
        have ⟨hneB, hincx⟩ := Bool.and_eq_true_iff.mp hx
        have hne : x ≠ v1 := fun heq => by rw [heq] at hneB; simp at hneB
        dsimp only [f]; simp only [hne, ↓reduceDIte]
        unfold incDropV1; rw [bh_skipVert_unskipVert v1 x hne]; exact hincx
      · intro x1 _ x2 _ hx1 hx2 hfeq
        have hne1 : x1 ≠ v1 := fun heq => by
          have := (Bool.and_eq_true_iff.mp hx1).1; rw [heq] at this; simp at this
        have hne2 : x2 ≠ v1 := fun heq => by
          have := (Bool.and_eq_true_iff.mp hx2).1; rw [heq] at this; simp at this
        dsimp only [f] at hfeq; simp only [hne1, hne2, ↓reduceDIte] at hfeq
        have hsk := congrArg (skipVert v1) hfeq
        rw [bh_skipVert_unskipVert v1 x1 hne1, bh_skipVert_unskipVert v1 x2 hne2] at hsk
        exact hsk
  unfold setCard at hbij ⊢
  rw [hbij]; exact hrem

private def bh_liftPartIsolateV1 {n' : Nat} (v1 : Fin n')
    (pSub : Fin (n' - 1) → Fin (n' - 1)) (x : Fin n') : Fin n' :=
  if h : x = v1 then v1
  else skipVert v1 (pSub (bh_unskipVert v1 x h))

private theorem bh_liftPartIsolateV1_v1 {n' : Nat} (v1 : Fin n')
    (pSub : Fin (n' - 1) → Fin (n' - 1)) :
    bh_liftPartIsolateV1 v1 pSub v1 = v1 := by
  unfold bh_liftPartIsolateV1; simp

private theorem bh_liftPartIsolateV1_skip {n' : Nat} (v1 : Fin n')
    (pSub : Fin (n' - 1) → Fin (n' - 1)) (w : Fin (n' - 1)) :
    bh_liftPartIsolateV1 v1 pSub (skipVert v1 w) = skipVert v1 (pSub w) := by
  unfold bh_liftPartIsolateV1
  have hne := skipVert_ne v1 w
  simp only [hne, ↓reduceDIte]
  rw [bh_unskipVert_skipVert]

private theorem bh_liftPartIsolateV1_ne_v1 {n' : Nat} (v1 : Fin n')
    (pSub : Fin (n' - 1) → Fin (n' - 1)) {x : Fin n'} (hx : x ≠ v1) :
    bh_liftPartIsolateV1 v1 pSub x ≠ v1 := by
  unfold bh_liftPartIsolateV1
  simp only [hx, ↓reduceDIte]
  exact skipVert_ne v1 _

private theorem bh_numParts_liftPartIsolateV1 {n' : Nat} (hn' : 2 ≤ n') (v1 : Fin n')
    (pSub : Fin (n' - 1) → Fin (n' - 1)) :
    numParts (bh_liftPartIsolateV1 v1 pSub) = numParts pSub + 1 := by
  let pTil := bh_liftPartIsolateV1 v1 pSub
  have hrem := countP_remove_one (bh_isPartRep pTil) (noDup_finRange n') (mem_finRange v1)
  have hv1_rep : bh_isPartRep pTil v1 = true :=
    List.any_eq_true.mpr ⟨v1, mem_finRange v1, by
      dsimp only [pTil]; rw [bh_liftPartIsolateV1_v1, beq_self_eq_true]⟩
  rw [hv1_rep] at hrem
  change (List.finRange n').countP (fun c => (c != v1) && bh_isPartRep pTil c) + 1 = numParts pTil at hrem
  have hbij : (List.finRange n').countP (fun c => (c != v1) && bh_isPartRep pTil c) = numParts pSub := by
    apply Nat.le_antisymm
    · let f : Fin n' → Fin (n' - 1) := fun c =>
        if hc : c = v1 then ⟨0, by omega⟩ else bh_unskipVert v1 c hc
      unfold numParts
      apply countP_le_of_inj_map (List.finRange n') (List.finRange (n' - 1)) _ _
        f (noDup_finRange n')
      · intro _ _ _; exact mem_finRange _
      · intro c _ hc
        have ⟨hneB, hrep⟩ := Bool.and_eq_true_iff.mp hc
        have hne : c ≠ v1 := fun heq => by rw [heq] at hneB; simp at hneB
        dsimp only [f]; simp only [hne, ↓reduceDIte]
        have ⟨x, _, hpx⟩ := List.any_eq_true.mp hrep
        have hpx_eq : pTil x = c := beq_iff_eq.mp hpx
        have hxne : x ≠ v1 := fun heq => hne (by rw [← hpx_eq, heq]; exact bh_liftPartIsolateV1_v1 v1 pSub)
        refine List.any_eq_true.mpr ⟨bh_unskipVert v1 x hxne, mem_finRange _, beq_iff_eq.mpr ?_⟩
        apply skipVert_inj v1
        rw [bh_skipVert_unskipVert v1 c hne]
        have : pTil x = skipVert v1 (pSub (bh_unskipVert v1 x hxne)) := by
          unfold pTil bh_liftPartIsolateV1; simp only [hxne, ↓reduceDIte]
        exact this.symm.trans hpx_eq
      · intro c1 _ c2 _ hc1 hc2 hfeq
        have hne1 : c1 ≠ v1 := fun heq => by
          have := (Bool.and_eq_true_iff.mp hc1).1; rw [heq] at this; simp at this
        have hne2 : c2 ≠ v1 := fun heq => by
          have := (Bool.and_eq_true_iff.mp hc2).1; rw [heq] at this; simp at this
        dsimp only [f] at hfeq; simp only [hne1, hne2, ↓reduceDIte] at hfeq
        have hsk := congrArg (skipVert v1) hfeq
        rw [bh_skipVert_unskipVert v1 c1 hne1, bh_skipVert_unskipVert v1 c2 hne2] at hsk
        exact hsk
    · unfold numParts
      apply countP_le_of_inj_map (List.finRange (n' - 1)) (List.finRange n') _ _
        (skipVert v1) (noDup_finRange (n' - 1))
      · intro _ _ _; exact mem_finRange _
      · intro d _ hd
        have ⟨w, _, hpw⟩ := List.any_eq_true.mp hd
        refine Bool.and_eq_true_iff.mpr ⟨bne_eq_true_of_ne (skipVert_ne v1 w |> fun _ => skipVert_ne v1 d), ?_⟩
        refine List.any_eq_true.mpr ⟨skipVert v1 w, mem_finRange _, beq_iff_eq.mpr ?_⟩
        dsimp only [pTil]
        rw [bh_liftPartIsolateV1_skip, beq_iff_eq.mp hpw]
      · intro d1 _ d2 _ _ _ heq; exact skipVert_inj v1 heq
  change numParts pTil = numParts pSub + 1
  omega

private theorem bh_crossesPart_liftPartIsolateV1 {n' m : Nat} (v1 : Fin n')
    (inc : Fin m → Fin n' → Bool) (pSub : Fin (n' - 1) → Fin (n' - 1))
    {h : Fin m} (hcard : 2 ≤ setCard (inc h)) :
    crossesPart inc (bh_liftPartIsolateV1 v1 pSub) h =
      (crossesPart (incDropV1 v1 inc) pSub h || inc h v1) := by
  let pTil := bh_liftPartIsolateV1 v1 pSub
  have hiff : crossesPart inc pTil h = true ↔
      (crossesPart (incDropV1 v1 inc) pSub h || inc h v1) = true := by
    rw [bh_crossesPart_iff, Bool.or_eq_true_iff, bh_crossesPart_iff]
    constructor
    · intro ⟨u, v, hu, hv, hne⟩
      cases decEq u v1 with
      | isTrue huv1 => exact Or.inr (huv1 ▸ hu)
      | isFalse huv1 =>
        cases decEq v v1 with
        | isTrue hvv1 => exact Or.inr (hvv1 ▸ hv)
        | isFalse hvv1 =>
          left
          refine ⟨bh_unskipVert v1 u huv1, bh_unskipVert v1 v hvv1, ?_, ?_, ?_⟩
          · unfold incDropV1; rw [bh_skipVert_unskipVert]; exact hu
          · unfold incDropV1; rw [bh_skipVert_unskipVert]; exact hv
          · intro hp; apply hne
            have hu' : pTil u = skipVert v1 (pSub (bh_unskipVert v1 u huv1)) := by
              unfold pTil bh_liftPartIsolateV1; simp only [huv1, ↓reduceDIte]
            have hv' : pTil v = skipVert v1 (pSub (bh_unskipVert v1 v hvv1)) := by
              unfold pTil bh_liftPartIsolateV1; simp only [hvv1, ↓reduceDIte]
            rw [hu', hv', hp]
    · intro hor
      cases hor with
      | inl hcr =>
        have ⟨w1, w2, hw1, hw2, hne⟩ := hcr
        refine ⟨skipVert v1 w1, skipVert v1 w2, hw1, hw2, fun hp => hne ?_⟩
        dsimp only [pTil] at hp
        rw [bh_liftPartIsolateV1_skip, bh_liftPartIsolateV1_skip] at hp
        exact skipVert_inj v1 hp
      | inr hv1 =>
        have ⟨x, y, hxy, hx, hy⟩ := (setCard_ge_two_iff (inc h)).mp hcard
        cases decEq x v1 with
        | isTrue hxv =>
          have hyv : y ≠ v1 := fun h => hxy (hxv.trans h.symm)
          exact ⟨v1, y, hv1, hy, fun hp => bh_liftPartIsolateV1_ne_v1 v1 pSub hyv (hp.symm.trans (bh_liftPartIsolateV1_v1 v1 pSub))⟩
        | isFalse hxv =>
          exact ⟨v1, x, hv1, hx, fun hp => bh_liftPartIsolateV1_ne_v1 v1 pSub hxv (hp.symm.trans (bh_liftPartIsolateV1_v1 v1 pSub))⟩
  cases h1 : crossesPart inc pTil h <;> cases h2 : (crossesPart (incDropV1 v1 inc) pSub h || inc h v1)
  · rfl
  · exfalso; have := hiff.mpr h2; rw [this] at h1; cases h1
  · exfalso; have := hiff.mp h1; rw [this] at h2; cases h2
  · rfl

/-- Exact Case A cut inequalities (both general `q ≥ 2` and tight `q = 2`) for any `pSub` on `S''`. -/
private theorem bh_caseA_cut_ineq {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hn' : 3 ≤ n') (v1 : Fin n') (hv1_deg : inst.vertexDeg v1 = L)
    (pSub : Fin (n' - 1) → Fin (n' - 1)) (hq : 2 ≤ numParts pSub) :
    let a2 := (List.finRange M).countP (fun h =>
      bh_isH0Plus inst h && !bh_isH0_3 inst h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) pSub h)
    let a3 := (List.finRange M).countP (fun h =>
      bh_isH0_3 inst h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) pSub h)
    let av_cr := (List.finRange M).countP (fun h =>
      bh_isH0_3 inst h && inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) pSub h)
    let eQ' := eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub
    setCard (fun h => bh_isH0Plus inst h && crossesPart (incDropV1 v1 inst.inc) pSub h) = a2 + a3 + av_cr ∧
    sumFin M (fun h => if bh_isH0Plus inst h && crossesPart (incDropV1 v1 inst.inc) pSub h
      then bhStdWeightNum inst h else 0) = 2 * k * a2 + 3 * k * (a3 + av_cr) ∧
    (numParts pSub - 2) * L + (2 * bh_bTot inst v1 + inst.totalQ v1) ≤ 2 * a2 + 3 * a3 + av_cr + eQ' ∧
    (numParts pSub = 2 → 2 * bh_bTot inst v1 + inst.totalQ v1 ≤ 2 * a2 + 2 * a3 + av_cr + eQ') := by
  intro a2 a3 av_cr eQ'
  let pTil := bh_liftPartIsolateV1 v1 pSub
  have hnp_til : numParts pTil = numParts pSub + 1 := bh_numParts_liftPartIsolateV1 (by omega) v1 pSub
  -- Helper: any edge of `H0_2 ⊔ I0_3` incident to `v1` has only 1 vertex in `S''`, so does NOT cross `pSub`!
  have hnot_cross_size2_v1 : ∀ h : Fin M, bh_isH0Plus inst h = true → bh_isH0_3 inst h = false →
      inst.inc h v1 = true → crossesPart (incDropV1 v1 inst.inc) pSub h = false := by
    intro h hH hnot3 hv1
    have hcard2 : setCard (inst.inc h) = 2 := by
      have hc := inst.inc_card h
      unfold bh_isH0Plus at hH; unfold bh_isH0_3 at hnot3
      cases hk : inst.kind h with
      | h0_3 => rw [hk] at hnot3; cases hnot3
      | h0_2 => rw [hk] at hc; exact hc
      | i0_3 => rw [hk] at hc; exact hc
      | qEdge _ => rw [hk] at hH; cases hH
    have hcd := bh_card_incDropV1 (by omega : 2 ≤ n') v1 inst.inc h
    rw [hv1, hcard2] at hcd
    have hle1 : bh_partsHit (incDropV1 v1 inst.inc) pSub h ≤ 1 := by
      have := bh_partsHit_le_card (incDropV1 v1 inst.inc) pSub h; unfold b2n at hcd; simp at hcd; omega
    cases hcr : crossesPart (incDropV1 v1 inst.inc) pSub h
    · rfl
    · exfalso; have := (bh_crossesPart_iff_two_le_partsHit _ pSub h).mp hcr; omega
  -- Identity 1: `setCard (H0plus && cross pSub) = a2 + a3 + av_cr`
  have hcard_eq : setCard (fun h => bh_isH0Plus inst h && crossesPart (incDropV1 v1 inst.inc) pSub h) =
      a2 + a3 + av_cr := by
    unfold setCard a2 a3 av_cr
    rw [← bh_sumFin_b2n, ← bh_sumFin_b2n, ← bh_sumFin_b2n, ← bh_sumFin_b2n, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro h
    cases hH : bh_isH0Plus inst h
    · have h3f : bh_isH0_3 inst h = false := by
        unfold bh_isH0Plus at hH; unfold bh_isH0_3
        cases hk : inst.kind h with
        | h0_3 => rw [hk] at hH; cases hH
        | h0_2 | i0_3 | qEdge _ => rfl
      rw [h3f]; rfl
    · cases h3 : bh_isH0_3 inst h
      · cases hv1 : inst.inc h v1
        · cases crossesPart (incDropV1 v1 inst.inc) pSub h <;> rfl
        · rw [hnot_cross_size2_v1 h hH h3 hv1]; rfl
      · cases inst.inc h v1 <;> cases crossesPart (incDropV1 v1 inst.inc) pSub h <;> rfl
  -- Identity 2: weighted sum = `2 * k * a2 + 3 * k * (a3 + av_cr)`
  have hwt_eq : sumFin M (fun h => if bh_isH0Plus inst h && crossesPart (incDropV1 v1 inst.inc) pSub h
      then bhStdWeightNum inst h else 0) = 2 * k * a2 + 3 * k * (a3 + av_cr) := by
    rw [Nat.mul_add]
    unfold a2 a3 av_cr
    rw [← bh_listSum_ite_const _ _ (2 * k), ← bh_listSum_ite_const _ _ (3 * k),
        ← bh_listSum_ite_const _ _ (3 * k),
        ← bh_sumFin_eq_listSum, ← bh_sumFin_eq_listSum, ← bh_sumFin_eq_listSum,
        ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro h
    cases hk : inst.kind h with
    | h0_3 =>
      have hH : bh_isH0Plus inst h = true := by unfold bh_isH0Plus; rw [hk]; rfl
      have h3 : bh_isH0_3 inst h = true := by unfold bh_isH0_3; rw [hk]
      have hw : bhStdWeightNum inst h = 3 * k := by unfold bhStdWeightNum; rw [hk]
      rw [hH, h3, hw]; cases inst.inc h v1 <;> cases crossesPart (incDropV1 v1 inst.inc) pSub h <;> simp
    | h0_2 =>
      have hH : bh_isH0Plus inst h = true := by unfold bh_isH0Plus; rw [hk]; rfl
      have h3 : bh_isH0_3 inst h = false := by unfold bh_isH0_3; rw [hk]
      have hw : bhStdWeightNum inst h = 2 * k := by unfold bhStdWeightNum; rw [hk]
      rw [hH, h3, hw]
      cases hv1 : inst.inc h v1
      · cases crossesPart (incDropV1 v1 inst.inc) pSub h <;> simp
      · rw [hnot_cross_size2_v1 h hH h3 hv1]; simp
    | i0_3 =>
      have hH : bh_isH0Plus inst h = true := by unfold bh_isH0Plus; rw [hk]; rfl
      have h3 : bh_isH0_3 inst h = false := by unfold bh_isH0_3; rw [hk]
      have hw : bhStdWeightNum inst h = 2 * k := by unfold bhStdWeightNum; rw [hk]
      rw [hH, h3, hw]
      cases hv1 : inst.inc h v1
      · cases crossesPart (incDropV1 v1 inst.inc) pSub h <;> simp
      · rw [hnot_cross_size2_v1 h hH h3 hv1]; simp
    | qEdge _ =>
      have hH : bh_isH0Plus inst h = false := by unfold bh_isH0Plus; rw [hk]; rfl
      have h3 : bh_isH0_3 inst h = false := by unfold bh_isH0_3; rw [hk]
      rw [hH, h3]; simp
  -- Key inner bound: for every `h : Fin M`, count of `c ≠ v1` cut by `h` in `pTil` ≤ `partsHit (incDropV1) pSub h`
  have hinner_le_partsHit : ∀ h : Fin M,
      sumFin n' (fun c => if bh_isPartRep pTil c && (c != v1) then
        b2n (bh_hyperCut inst.inc (bh_partOf pTil c) h) else 0) ≤
      bh_partsHit (incDropV1 v1 inst.inc) pSub h := by
    intro h
    have hcnt : sumFin n' (fun c => if bh_isPartRep pTil c && (c != v1) then
          b2n (bh_hyperCut inst.inc (bh_partOf pTil c) h) else 0) =
        (List.finRange n').countP (fun c =>
          bh_isPartRep pTil c && (c != v1) && bh_hyperCut inst.inc (bh_partOf pTil c) h) := by
      rw [← bh_sumFin_b2n]
      apply sumFin_congr; intro c
      cases (bh_isPartRep pTil c && (c != v1)) <;> rfl
    rw [hcnt]; unfold bh_partsHit
    let f : Fin n' → Fin (n' - 1) := fun c =>
      if hc : c = v1 then ⟨0, by omega⟩ else bh_unskipVert v1 c hc
    apply countP_le_of_inj_map (List.finRange n') (List.finRange (n' - 1)) _ _ f (noDup_finRange n')
    · intro _ _ _; exact mem_finRange _
    · intro c _ hc
      have ⟨h1, hcut⟩ := Bool.and_eq_true_iff.mp hc
      have hneB := (Bool.and_eq_true_iff.mp h1).2
      have hne : c ≠ v1 := fun heq => by rw [heq] at hneB; simp at hneB
      dsimp only [f]; simp only [hne, ↓reduceDIte]
      have hin := (Bool.and_eq_true_iff.mp hcut).1
      have ⟨x, _, hxp⟩ := List.any_eq_true.mp hin
      have ⟨hincx, hptx⟩ := Bool.and_eq_true_iff.mp hxp
      have hpx_eq : pTil x = c := beq_iff_eq.mp hptx
      have hxne : x ≠ v1 := fun heq => hne (by rw [← hpx_eq, heq]; exact bh_liftPartIsolateV1_v1 v1 pSub)
      refine List.any_eq_true.mpr ⟨bh_unskipVert v1 x hxne, mem_finRange _, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by unfold incDropV1; rw [bh_skipVert_unskipVert]; exact hincx, beq_iff_eq.mpr ?_⟩
      apply skipVert_inj v1
      rw [bh_skipVert_unskipVert v1 c hne]
      have : pTil x = skipVert v1 (pSub (bh_unskipVert v1 x hxne)) := by
        unfold pTil bh_liftPartIsolateV1; simp only [hxne, ↓reduceDIte]
      exact this.symm.trans hpx_eq
    · intro c1 _ c2 _ hc1 hc2 hfeq
      have hne1 : c1 ≠ v1 := fun heq => by
        have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc1).1).2; rw [heq] at this; simp at this
      have hne2 : c2 ≠ v1 := fun heq => by
        have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc2).1).2; rw [heq] at this; simp at this
      dsimp only [f] at hfeq; simp only [hne1, hne2, ↓reduceDIte] at hfeq
      have hsk := congrArg (skipVert v1) hfeq
      rw [bh_skipVert_unskipVert v1 c1 hne1, bh_skipVert_unskipVert v1 c2 hne2] at hsk
      exact hsk
  -- Swap `bh_cutSumH0PlusSkip inst pTil v1` to sum over `Fin M`
  have hswap_skip : bh_cutSumH0PlusSkip inst pTil v1 =
      sumFin M (fun h => if bh_isH0Plus inst h then
        sumFin n' (fun c => if bh_isPartRep pTil c && (c != v1) then
          b2n (bh_hyperCut inst.inc (bh_partOf pTil c) h) else 0) else 0) := by
    unfold bh_cutSumH0PlusSkip
    rw [bh_sumFin_eq_listSum, bh_sumFin_eq_listSum]
    have h1 : listSum (List.finRange n') (fun c => if bh_isPartRep pTil c && (c != v1) then
          (List.finRange M).countP (fun h => bh_isH0Plus inst h && bh_hyperCut inst.inc (bh_partOf pTil c) h) else 0) =
        listSum (List.finRange n') (fun c => listSum (List.finRange M) (fun h =>
          if bh_isPartRep pTil c && (c != v1) then b2n (bh_isH0Plus inst h && bh_hyperCut inst.inc (bh_partOf pTil c) h) else 0)) := by
      apply listSum_congr; intro c _
      cases (bh_isPartRep pTil c && (c != v1))
      · exact (listSum_zero _).symm
      · exact (listSum_b2n _ _).symm
    rw [h1, listSum_swap]
    apply listSum_congr; intro h _
    rw [← bh_sumFin_eq_listSum]
    cases hH : bh_isH0Plus inst h
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact Eq.trans (sumFin_congr (fun c => by cases (bh_isPartRep pTil c && (c != v1)) <;> rfl))
        (sumFin_zero n')
    · simp only [Bool.true_and, ↓reduceIte]
  -- Pointwise bound for `h ∈ H0plus` when `inst.inc h v1 = false` and `crossesPart (incDropV1) pSub h = false`: inner sum = 0!
  have hinner_zero_of_ncr : ∀ h : Fin M, inst.inc h v1 = false →
      crossesPart (incDropV1 v1 inst.inc) pSub h = false →
      sumFin n' (fun c => if bh_isPartRep pTil c && (c != v1) then
        b2n (bh_hyperCut inst.inc (bh_partOf pTil c) h) else 0) = 0 := by
    intro h hnv1 hncr
    have htil_ncr : crossesPart inst.inc pTil h = false := by
      dsimp only [pTil]
      rw [bh_crossesPart_liftPartIsolateV1 v1 inst.inc pSub (bh_inc_card_ge_two inst h), hncr, hnv1]; rfl
    have hall0 := bh_sum_hyperCut_parts inst.inc pTil h
    rw [htil_ncr] at hall0; simp only [Bool.false_eq_true, ↓reduceIte] at hall0
    have hle : sumFin n' (fun c => if bh_isPartRep pTil c && (c != v1) then
          b2n (bh_hyperCut inst.inc (bh_partOf pTil c) h) else 0) ≤
        sumFin n' (fun c => if bh_isPartRep pTil c then b2n (bh_hyperCut inst.inc (bh_partOf pTil c) h) else 0) :=
      sumFin_le (fun c => by cases bh_isPartRep pTil c <;> cases (c != v1) <;> simp)
    omega
  -- Upper bound on `bh_cutSumH0PlusSkip inst pTil v1` for general `q ≥ 2` and `q = 2`
  have hb0 : b2n false = 0 := rfl
  have hb1 : b2n true = 1 := rfl
  have hskip_ub_gen : bh_cutSumH0PlusSkip inst pTil v1 ≤ 2 * a2 + 3 * a3 + av_cr + bh_hv inst v1 := by
    rw [hswap_skip]
    unfold a2 a3 av_cr bh_hv
    rw [← bh_listSum_ite_const _ _ 2, ← bh_listSum_ite_const _ _ 3,
        ← bh_sumFin_b2n, ← bh_sumFin_b2n,
        ← bh_sumFin_eq_listSum, ← bh_sumFin_eq_listSum,
        ← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_le; intro h
    cases hH : bh_isH0Plus inst h
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      have hph := hinner_le_partsHit h
      have hph_card := bh_partsHit_le_card (incDropV1 v1 inst.inc) pSub h
      have hcd := bh_card_incDropV1 (by omega : 2 ≤ n') v1 inst.inc h
      have hcard := inst.inc_card h
      cases h3 : bh_isH0_3 inst h
      · have hcard2 : setCard (inst.inc h) = 2 := by
          unfold bh_isH0Plus at hH; unfold bh_isH0_3 at h3
          cases hk : inst.kind h with
          | h0_3 => rw [hk] at h3; cases h3
          | h0_2 => rw [hk] at hcard; exact hcard
          | i0_3 => rw [hk] at hcard; exact hcard
          | qEdge _ => rw [hk] at hH; cases hH
        cases hv1 : inst.inc h v1
        · cases hcr : crossesPart (incDropV1 v1 inst.inc) pSub h
          · rw [hinner_zero_of_ncr h hv1 hcr]; simp
          · simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Bool.false_and, Bool.false_eq_true, hb0]
            rw [hv1, hb0] at hcd; omega
        · rw [hv1, hb1] at hcd
          simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hb0, hb1]
          omega
      · have hcard3 : setCard (inst.inc h) = 3 := by
          unfold bh_isH0_3 at h3
          cases hk : inst.kind h with
          | h0_3 => rw [hk] at hcard; exact hcard
          | h0_2 | i0_3 | qEdge _ => rw [hk] at h3; cases h3
        cases hv1 : inst.inc h v1
        · cases hcr : crossesPart (incDropV1 v1 inst.inc) pSub h
          · rw [hinner_zero_of_ncr h hv1 hcr]; simp
          · rw [hv1, hb0] at hcd
            simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.not_false,
              Bool.true_and, Bool.false_eq_true, ↓reduceIte, hb0]
            omega
        · rw [hv1, hb1] at hcd
          cases hcr : crossesPart (incDropV1 v1 inst.inc) pSub h
          · have hlt2 : bh_partsHit (incDropV1 v1 inst.inc) pSub h < 2 := by
              cases Nat.lt_or_ge (bh_partsHit (incDropV1 v1 inst.inc) pSub h) 2 with
              | inl hlt => exact hlt
              | inr hge => rw [(bh_crossesPart_iff_two_le_partsHit _ pSub h).mpr hge] at hcr; cases hcr
            simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb0, hb1]
            omega
          · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hb1]
            omega
  have hskip_ub_q2 : numParts pSub = 2 → bh_cutSumH0PlusSkip inst pTil v1 ≤ 2 * a2 + 2 * a3 + av_cr + bh_hv inst v1 := by
    intro hq2
    rw [hswap_skip]
    unfold a2 a3 av_cr bh_hv
    rw [← bh_listSum_ite_const _ _ 2, ← bh_listSum_ite_const _ _ 2,
        ← bh_sumFin_b2n, ← bh_sumFin_b2n,
        ← bh_sumFin_eq_listSum, ← bh_sumFin_eq_listSum,
        ← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_le; intro h
    cases hH : bh_isH0Plus inst h
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      have hph := hinner_le_partsHit h
      have hph_np := bh_partsHit_le_numParts (incDropV1 v1 inst.inc) pSub h
      have hph_card := bh_partsHit_le_card (incDropV1 v1 inst.inc) pSub h
      have hcd := bh_card_incDropV1 (by omega : 2 ≤ n') v1 inst.inc h
      have hcard := inst.inc_card h
      cases h3 : bh_isH0_3 inst h
      · have hcard2 : setCard (inst.inc h) = 2 := by
          unfold bh_isH0Plus at hH; unfold bh_isH0_3 at h3
          cases hk : inst.kind h with
          | h0_3 => rw [hk] at h3; cases h3
          | h0_2 => rw [hk] at hcard; exact hcard
          | i0_3 => rw [hk] at hcard; exact hcard
          | qEdge _ => rw [hk] at hH; cases hH
        cases hv1 : inst.inc h v1
        · cases hcr : crossesPart (incDropV1 v1 inst.inc) pSub h
          · rw [hinner_zero_of_ncr h hv1 hcr]; simp
          · simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Bool.false_and, Bool.false_eq_true, hb0]
            omega
        · rw [hv1, hb1] at hcd
          simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hb0, hb1]
          omega
      · cases hv1 : inst.inc h v1
        · cases hcr : crossesPart (incDropV1 v1 inst.inc) pSub h
          · rw [hinner_zero_of_ncr h hv1 hcr]; simp
          · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.not_false,
              Bool.true_and, Bool.false_eq_true, ↓reduceIte, hb0]
            omega
        · cases hcr : crossesPart (incDropV1 v1 inst.inc) pSub h
          · have hlt2 : bh_partsHit (incDropV1 v1 inst.inc) pSub h < 2 := by
              cases Nat.lt_or_ge (bh_partsHit (incDropV1 v1 inst.inc) pSub h) 2 with
              | inl hlt => exact hlt
              | inr hge => rw [(bh_crossesPart_iff_two_le_partsHit _ pSub h).mpr hge] at hcr; cases hcr
            simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb0, hb1]
            omega
          · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hb1]
            omega
  -- Apply Lemma 3.5(2) `(⋆⋆)` to `pTil` at `v1`!
  have hss := bh_cut_identity_star_star inst (p := pTil) (by omega) v1
  have hpv1 : pTil v1 = v1 := bh_liftPartIsolateV1_v1 v1 pSub
  rw [hpv1, hnp_til] at hss
  have heQ'_eq : eCross1 inst.inc (fun h => bh_isQ inst h && !inst.inc h v1) pTil = eQ' := by
    unfold eQ' eCross1
    apply countP_congr; intro h _
    dsimp only [pTil]
    cases hv1 : inst.inc h v1
    · rw [bh_crossesPart_liftPartIsolateV1 v1 inst.inc pSub (bh_inc_card_ge_two inst h), hv1, Bool.or_false]
    · simp
  rw [heQ'_eq] at hss
  have hdeg := bh_vertexDeg_decomp inst v1
  have hmul : (numParts pSub - 2) * L + L = (numParts pSub + 1 - 2) * L := by
    calc (numParts pSub - 2) * L + L = (numParts pSub - 2) * L + 1 * L := by rw [Nat.one_mul]
      _ = ((numParts pSub - 2) + 1) * L := (Nat.add_mul _ _ _).symm
      _ = (numParts pSub + 1 - 2) * L := by congr 1; omega
  refine ⟨hcard_eq, hwt_eq, by omega, fun hq2 => ?_⟩
  have hub2 := hskip_ub_q2 hq2
  rw [hq2] at hss; simp at hss
  omega

/-- Helper: decomposing `c_v1`, `C'`, `eQ'` across colors `i : Fin k`. -/
private theorem bh_color_Q_splits {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (pSub : Fin (n' - 1) → Fin (n' - 1)) :
    let ci : Fin k → Nat := fun i => (List.finRange M).countP (fun h => bh_isEi inst i h && inst.inc h v1)
    let eQi' : Fin k → Nat := fun i => eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isEi inst i h && !inst.inc h v1) pSub
    let C' := (List.finRange M).countP (fun h => bh_isQ inst h && !inst.inc h v1)
    inst.totalQ v1 + C' = bhCtot inst ∧
    sumFin k ci = inst.totalQ v1 ∧
    sumFin k eQi' = eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub ∧
    eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub ≤ C' ∧
    (∀ i : Fin k, ci i + eQi' i ≤ (List.finRange M).countP (bh_isEi inst i)) ∧
    sumFin k (fun i => (List.finRange M).countP (fun h => bh_isEi inst i h && !inst.inc h v1)) = C' := by
  intro ci eQi' C'
  have hQ_part : ∀ (P : Fin M → Bool),
      sumFin k (fun i => (List.finRange M).countP (fun h => bh_isEi inst i h && P h)) =
      (List.finRange M).countP (fun h => bh_isQ inst h && P h) := by
    intro P
    rw [bh_sumFin_eq_listSum, ← listSum_b2n]
    have h1 : listSum (List.finRange k) (fun i => (List.finRange M).countP (fun h => bh_isEi inst i h && P h)) =
        listSum (List.finRange k) (fun i => listSum (List.finRange M) (fun h => b2n (bh_isEi inst i h && P h))) :=
      listSum_congr _ (fun i _ => (listSum_b2n _ _).symm)
    rw [h1, listSum_swap]
    apply listSum_congr; intro h _
    rw [listSum_b2n]
    cases hk : inst.kind h with
    | h0_3 | h0_2 | i0_3 =>
      unfold bh_isQ bh_isEi; rw [hk]
      simp only [AtomEdgeKind.isQEdge, Bool.false_and, b2n, Bool.false_eq_true, ↓reduceIte]
      exact countP_eq_zero_of_false _ (fun i => by rw [bh_atomEdgeKind_beq_qEdge_iff]; rfl) _
    | qEdge j =>
      unfold bh_isQ bh_isEi; rw [hk]
      cases hPh : P h
      · simp only [AtomEdgeKind.isQEdge, Bool.and_false, b2n, Bool.false_eq_true, ↓reduceIte]
        exact countP_eq_zero_of_false _ (fun _ => rfl) _
      · simp only [AtomEdgeKind.isQEdge, Bool.and_true, b2n, ↓reduceIte]
        have hcongr : (List.finRange k).countP (fun i => AtomEdgeKind.qEdge j == AtomEdgeKind.qEdge i) =
            (List.finRange k).countP (fun i => i == j) := by
          apply countP_congr; intro i _
          rw [bh_atomEdgeKind_beq_qEdge_iff]; dsimp only
          cases hij : (i == j)
          · exact beq_eq_false_of_ne (fun hji => by rw [hji, beq_self_eq_true] at hij; cases hij)
          · rw [beq_iff_eq.mp hij, beq_self_eq_true]
        rw [hcongr, countP_finRange_beq]
  refine ⟨?_, hQ_part (fun h => inst.inc h v1), ?_, ?_, ?_, hQ_part (fun h => !inst.inc h v1)⟩
  · unfold ChildAtomInstance.totalQ C' bhCtot bh_isQ
    exact (countP_add_diff (fun h => (inst.kind h).isQEdge) (fun h => inst.inc h v1) (List.finRange M)).symm
  · have h2 := hQ_part (fun h => !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) pSub h)
    unfold eQi' eCross1
    have hL : sumFin k (fun i => (List.finRange M).countP (fun h =>
          (bh_isEi inst i h && !inst.inc h v1) && crossesPart (incDropV1 v1 inst.inc) pSub h)) =
        sumFin k (fun i => (List.finRange M).countP (fun h =>
          bh_isEi inst i h && (!inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) pSub h))) :=
      sumFin_congr (fun i => countP_congr _ (fun h _ => Bool.and_assoc _ _ _))
    have hR : (List.finRange M).countP (fun h =>
          (bh_isQ inst h && !inst.inc h v1) && crossesPart (incDropV1 v1 inst.inc) pSub h) =
        (List.finRange M).countP (fun h =>
          bh_isQ inst h && (!inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) pSub h)) :=
      countP_congr _ (fun h _ => Bool.and_assoc _ _ _)
    exact hL.trans (h2.trans hR.symm)
  · unfold eCross1 C'
    exact countP_le_of_imp _ _ (fun h hh => (Bool.and_eq_true_iff.mp hh).1) _
  · intro i
    have hsp := countP_add_diff (bh_isEi inst i) (fun h => inst.inc h v1) (List.finRange M)
    have hle : eQi' i ≤ (List.finRange M).countP (fun h => bh_isEi inst i h && !inst.inc h v1) := by
      unfold eQi' eCross1
      exact countP_le_of_imp _ _ (fun h hh => (Bool.and_eq_true_iff.mp hh).1) _
    unfold ci; omega

/-- **Step 5.2.1 (Full Rank of `\widetilde{M}_{v_1}`):**
    `r(\widetilde{M}_{v_1}) = k * (n' - 1)` unconditionally for all `c_{v_1}` under `21 * L ≤ 25 * (2 * b1 + c_v1)`. -/
private theorem bh_vertexDel_fullRank {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hk : 26 ≤ k) (hL_lo : 124 * k ≤ 25 * L) (hn' : 3 ≤ n')
    (v1 : Fin n') (hv1_deg : inst.vertexDeg v1 = L)
    (halpha : 21 * L ≤ 25 * (2 * inst.bUsed v1 + inst.totalQ v1)) :
    (vertexDeletionMatroid hn' v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc).rank setUniv =
      k * (n' - 1) := by
  have hL4_3 : 4 * k + 3 ≤ L := by omega
  have hTC := bh_tight_vertex_TC inst hn' hv1_deg
  have hdeg := bh_vertexDeg_decomp inst v1
  have hglob := bh_global_balance_star0 inst
  let b1 := inst.bUsed v1
  let c1 := inst.totalQ v1
  let A1 := 2 * b1 + c1
  have hA1_lo : 21 * L ≤ 25 * A1 := halpha
  let C' := (List.finRange M).countP (fun h => bh_isQ inst h && !inst.inc h v1)
  have hC'_bal : 2 * C' + A1 ≤ 2 * L - 2 * k + 4 := by
    have hb1_le := bh_sumFin_le_of_mem (fun v => inst.bUsed v) v1
    have hsplit := (bh_color_Q_splits inst v1 (fun _ => ⟨0, by omega⟩)).1
    change c1 + C' = bhCtot inst at hsplit
    unfold b1 c1 A1 at *
    omega
  rw [vertexDeletion_fullRank_iff]
  intro P S0
  rw [vertexDelActive_card_eq v1 (bh_isH0Plus inst) (bh_isEi inst) (bh_disj_H inst) (bh_disj_E inst) inst.inc P S0]
  let pSub := meetPart P
  let q := numParts pSub
  have hq_pos : 1 ≤ q := bh_numParts_pos (by omega : 0 < n' - 1) pSub
  let m0 := setCard S0
  have hm0_le : m0 ≤ k := setCard_le_n S0
  change m0 + sumFin k (fun i => numParts (P i) - 1) ≤
    setCard (fun h => bh_isH0Plus inst h &&
      (crossesPart (incDropV1 v1 inst.inc) pSub h || ((List.finRange k).any S0 && inst.inc h v1))) +
    sumFin k (fun i =>
      setCard (fun h => bh_isEi inst i h && inst.inc h v1 && S0 i) +
      setCard (fun h => bh_isEi inst i h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) (P i) h))
  let J : Fin k → Bool := fun i => decide (numParts (P i) < q)
  have hparts_le : sumFin k (fun i => numParts (P i) - 1) + setCard J ≤ k * (q - 1) := by
    unfold setCard; rw [← bh_sumFin_b2n, ← sumFin_add]
    have hle : sumFin k (fun i => (numParts (P i) - 1) + b2n (J i)) ≤ sumFin k (fun _ => q - 1) := by
      apply sumFin_le; intro i
      have hpos_i : 1 ≤ numParts (P i) := bh_numParts_pos (by omega : 0 < n' - 1) (P i)
      have hle_i : numParts (P i) ≤ q := numParts_le_meetPart P i
      unfold J b2n
      cases hlt : decide (numParts (P i) < q)
      · simp; omega
      · have := of_decide_eq_true hlt; simp; omega
    rw [bh_sumFin_const] at hle; exact hle
  let ci : Fin k → Nat := fun i => (List.finRange M).countP (fun h => bh_isEi inst i h && inst.inc h v1)
  let eQi' : Fin k → Nat := fun i => eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isEi inst i h && !inst.inc h v1) pSub
  have ⟨hC'_eq, hci_sum, heQ'_sum, heQ'_le_C', hci_eQi_le, hC'_sum⟩ := bh_color_Q_splits inst v1 pSub
  change inst.totalQ v1 + C' = bhCtot inst at hC'_eq
  change sumFin k ci = inst.totalQ v1 at hci_sum
  change sumFin k eQi' = eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub at heQ'_sum
  change eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub ≤ C' at heQ'_le_C'
  change ∀ i : Fin k, ci i + eQi' i ≤ (List.finRange M).countP (bh_isEi inst i) at hci_eQi_le
  change sumFin k (fun i => (List.finRange M).countP (fun h => bh_isEi inst i h && !inst.inc h v1)) = C' at hC'_sum
  -- Lower bound on the `E_col` sum in terms of `ci` (for `S0 i`) and `eQi'` (for `!J i`)
  have hE_lb :
      sumFin k (fun i => if S0 i then ci i else 0) +
      sumFin k (fun i => if !J i then eQi' i else 0) ≤
      sumFin k (fun i =>
        setCard (fun h => bh_isEi inst i h && inst.inc h v1 && S0 i) +
        setCard (fun h => bh_isEi inst i h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) (P i) h)) := by
    rw [← sumFin_add]
    apply sumFin_le; intro i
    have h1 : (if S0 i then ci i else 0) = setCard (fun h => bh_isEi inst i h && inst.inc h v1 && S0 i) := by
      unfold ci setCard
      cases hSi : S0 i
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
        exact (countP_eq_zero_of_false _ (fun _ => rfl) _).symm
      · simp only [↓reduceIte, Bool.and_true]
    have h2 : (if !J i then eQi' i else 0) ≤
        setCard (fun h => bh_isEi inst i h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) (P i) h) := by
      cases hJi : J i
      · simp only [Bool.not_false, ↓reduceIte]
        have hnotlt : ¬ (numParts (P i) < q) := fun hlt => by
          have ht : J i = true := decide_eq_true hlt; rw [ht] at hJi; cases hJi
        have hle_i : numParts (P i) ≤ q := numParts_le_meetPart P i
        have heq_i : numParts (P i) = q := by omega
        unfold eQi' eCross1 setCard
        dsimp only
        have hcongr : (List.finRange M).countP (fun h => (bh_isEi inst i h && !inst.inc h v1) && crossesPart (incDropV1 v1 inst.inc) pSub h) =
            (List.finRange M).countP (fun h => bh_isEi inst i h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) (P i) h) := by
          apply countP_congr; intro h _
          dsimp only [pSub]
          rw [bh_crossesPart_eq_meetPart_of_numParts_eq (incDropV1 v1 inst.inc) P heq_i h]
        rw [hcongr]
        exact Nat.le_refl _
      · exact Nat.zero_le _
    omega
  -- Split on `m0 = 0` vs `0 < m0`, and `q = 1` vs `2 ≤ q`
  cases Nat.eq_zero_or_pos m0 with
  | inl hm0 =>
    have hS0_allF : ∀ i : Fin k, S0 i = false := (setCard_eq_zero_iff S0).mp hm0
    have hany_F : (List.finRange k).any S0 = false := by
      cases ha : (List.finRange k).any S0
      · rfl
      · have ⟨i, _, hi⟩ := List.any_eq_true.mp ha; rw [hS0_allF i] at hi; cases hi
    cases Nat.lt_or_ge q 2 with
    | inl hq_lt2 =>
      -- **Case 1:** `m0 = 0, q = 1`
      have h0 : sumFin k (fun i => numParts (P i) - 1) = 0 :=
        Eq.trans (sumFin_congr (fun i => by
          have hle : numParts (P i) ≤ q := numParts_le_meetPart P i
          omega)) (sumFin_zero k)
      rw [hm0, h0]; exact Nat.zero_le _
    | inr hq_ge2 =>
      -- **Case A:** `m0 = 0, q ≥ 2`
      let a2 := (List.finRange M).countP (fun h =>
        bh_isH0Plus inst h && !bh_isH0_3 inst h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) pSub h)
      let a3 := (List.finRange M).countP (fun h =>
        bh_isH0_3 inst h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) pSub h)
      let av_cr := (List.finRange M).countP (fun h =>
        bh_isH0_3 inst h && inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) pSub h)
      have ⟨hcard_eq, _, hcut_gen, hcut_q2⟩ := bh_caseA_cut_ineq inst hn' v1 hv1_deg pSub hq_ge2
      change setCard (fun h => bh_isH0Plus inst h && crossesPart (incDropV1 v1 inst.inc) pSub h) =
        a2 + a3 + av_cr at hcard_eq
      change (q - 2) * L + (2 * bh_bTot inst v1 + inst.totalQ v1) ≤
        2 * a2 + 3 * a3 + av_cr + eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub at hcut_gen
      change q = 2 → 2 * bh_bTot inst v1 + inst.totalQ v1 ≤
        2 * a2 + 2 * a3 + av_cr + eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub at hcut_q2
      have hH_eq : setCard (fun h => bh_isH0Plus inst h &&
            (crossesPart (incDropV1 v1 inst.inc) pSub h || ((List.finRange k).any S0 && inst.inc h v1))) =
          a2 + a3 + av_cr := by
        rw [hany_F, ← hcard_eq]
        exact setCard_congr (fun h => by simp)
      have heQ'_split : sumFin k (fun i => if !J i then eQi' i else 0) +
          sumFin k (fun i => if J i then eQi' i else 0) =
          eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub := by
        rw [← heQ'_sum, ← sumFin_add]
        exact sumFin_congr (fun i => by cases J i <;> simp)
      have hA1_le_bTot : A1 ≤ 2 * bh_bTot inst v1 + inst.totalQ v1 := by
        unfold A1 b1 c1 bh_bTot; omega
      let Eact := a2 + a3 + av_cr + sumFin k (fun i => if !J i then eQi' i else 0)
      have hEact_def : Eact = a2 + a3 + av_cr + sumFin k (fun i => if !J i then eQi' i else 0) := rfl
      rw [hm0, Nat.zero_add]
      have hRHS_ge : Eact ≤
          setCard (fun h => bh_isH0Plus inst h &&
            (crossesPart (incDropV1 v1 inst.inc) pSub h || ((List.finRange k).any S0 && inst.inc h v1))) +
          sumFin k (fun i =>
            setCard (fun h => bh_isEi inst i h && inst.inc h v1 && S0 i) +
            setCard (fun h => bh_isEi inst i h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) (P i) h)) := by
        rw [hH_eq]; omega
      cases Nat.eq_or_lt_of_le hq_ge2 with
      | inl hq2_eq =>
        have hq2 : q = 2 := hq2_eq.symm
        have hc2 := hcut_q2 hq2
        cases Nat.eq_zero_or_pos (setCard J) with
        | inl hJ0 =>
          have hJF : ∀ i, J i = false := (setCard_eq_zero_iff J).mp hJ0
          have hQJ0 : sumFin k (fun i => if J i then eQi' i else 0) = 0 :=
            Eq.trans (sumFin_congr (fun i => by rw [hJF i]; rfl)) (sumFin_zero k)
          rw [hq2] at hparts_le; simp at hparts_le
          omega
        | inr hJpos =>
          rw [hq2] at hparts_le; simp at hparts_le
          omega
      | inr hq3 =>
        have hq2L : 25 * ((q - 2) * L) ≥ 124 * (k * (q - 2)) := by
          have h1 := Nat.mul_le_mul_left (q - 2) hL_lo
          have hl : (q - 2) * (124 * k) = 124 * (k * (q - 2)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (q - 2) 124, Nat.mul_assoc, Nat.mul_comm (q - 2) k]
          have hr : (q - 2) * (25 * L) = 25 * ((q - 2) * L) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (q - 2) 25, Nat.mul_assoc]
          rw [hl, hr] at h1; exact h1
        have hkq_split : k * (q - 1) = k * (q - 2) + k := by
          calc k * (q - 1) = k * ((q - 2) + 1) := by congr 1; omega
            _ = k * (q - 2) + k * 1 := Nat.mul_add _ _ _
            _ = k * (q - 2) + k := by rw [Nat.mul_one]
        have hkq2_ge : k ≤ k * (q - 2) := by
          have := Nat.mul_le_mul_left k (by omega : 1 ≤ q - 2); rwa [Nat.mul_one] at this
        cases Nat.eq_zero_or_pos (setCard J) with
        | inl hJ0 =>
          have hJF : ∀ i, J i = false := (setCard_eq_zero_iff J).mp hJ0
          have hQJ0 : sumFin k (fun i => if J i then eQi' i else 0) = 0 :=
            Eq.trans (sumFin_congr (fun i => by rw [hJF i]; rfl)) (sumFin_zero k)
          omega
        | inr hJpos =>
          omega
  | inr hm0_pos =>
    have ⟨i0, hi0⟩ := (setCard_pos_iff S0).mp hm0_pos
    have hany_T : (List.finRange k).any S0 = true :=
      List.any_eq_true.mpr ⟨i0, mem_finRange i0, hi0⟩
    cases Nat.lt_or_ge q 2 with
    | inl hq_lt2 =>
      -- **Case B1:** `m0 ≥ 1, q = 1`
      have h0 : sumFin k (fun i => numParts (P i) - 1) = 0 :=
        Eq.trans (sumFin_congr (fun i => by
          have hle : numParts (P i) ≤ q := numParts_le_meetPart P i
          omega)) (sumFin_zero k)
      have hH_ge : bh_hv inst v1 ≤
          setCard (fun h => bh_isH0Plus inst h &&
            (crossesPart (incDropV1 v1 inst.inc) pSub h || ((List.finRange k).any S0 && inst.inc h v1))) := by
        rw [hany_T]; unfold bh_hv setCard
        apply countP_le_of_imp; intro h hh
        have ⟨hH, hv1⟩ := Bool.and_eq_true_iff.mp hh
        rw [hH, hv1]; simp
      let S00 : Fin k → Bool := fun i => S0 i && decide (ci i = 0)
      let S01 : Fin k → Bool := fun i => S0 i && decide (0 < ci i)
      have hS0_split : setCard S00 + setCard S01 = m0 := by
        unfold m0 setCard; rw [← bh_sumFin_b2n, ← bh_sumFin_b2n, ← bh_sumFin_b2n, ← sumFin_add]
        apply sumFin_congr; intro i
        unfold S00 S01
        cases S0 i
        · rfl
        · cases Nat.eq_zero_or_pos (ci i) with
          | inl hz => simp [hz, b2n]
          | inr hp =>
            have hne : ci i ≠ 0 := by omega
            simp [hp, hne, b2n]
      have hS01_le : setCard S01 ≤ sumFin k (fun i => if S0 i then ci i else 0) := by
        unfold setCard; rw [← bh_sumFin_b2n]
        apply sumFin_le; intro i
        unfold S01 b2n
        cases S0 i
        · simp
        · cases hp : decide (0 < ci i)
          · simp
          · have := of_decide_eq_true hp; simp; omega
      have hS00_le : setCard S00 ≤ sumFin n' (fun v => inst.bUsed v) + C' := by
        have hcol_sum : sumFin k (fun i => sumFin n' (fun v => inst.b2UsedAt i v) +
            (List.finRange M).countP (fun h => bh_isEi inst i h && !inst.inc h v1)) =
            sumFin n' (fun v => inst.bUsed v) + C' := by
          rw [sumFin_add, hC'_sum]
          congr 1
          rw [bh_sumFin_eq_listSum, bh_sumFin_eq_listSum]
          have h1 : listSum (List.finRange k) (fun i => sumFin n' (fun v => inst.b2UsedAt i v)) =
              listSum (List.finRange k) (fun i => listSum (List.finRange n') (fun v => inst.b2UsedAt i v)) :=
            listSum_congr _ (fun i _ => bh_sumFin_eq_listSum _)
          rw [h1, listSum_swap]; rfl
        rw [← hcol_sum]; unfold setCard; rw [← bh_sumFin_b2n]
        apply sumFin_le; intro i
        unfold S00 b2n
        cases hSi : (S0 i && decide (ci i = 0))
        · simp
        · simp only [↓reduceIte]
          have hci0 : ci i = 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp hSi).2
          have hpos_i := inst.color_used_pos i
          have hsp := countP_add_diff (bh_isEi inst i) (fun h => inst.inc h v1) (List.finRange M)
          rw [bh_sumFin_eq_listSum]
          unfold ci at hci0
          unfold bh_isEi at hci0 hsp ⊢
          omega
      -- Combine `bh_deg_t0_eq`, `bh_unused_t0_ge`, `hdeg`, and `hTC`!
      have ht0 := bh_deg_t0_eq inst
      have hun := bh_unused_t0_ge inst
      have ht0_b : listSum (List.finRange n') (fun v => inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) =
          listSum (List.finRange n') inst.b2FreeAt + sumFin n' (fun v => inst.bUsed v) := by
        rw [listSum_add, bh_sumFin_eq_listSum]; rfl
      have ht0_q : (List.finRange M).countP (bh_isT0_3 inst) =
          (List.finRange M).countP (bh_isI0_3 inst) + bhCtot inst := by
        unfold bh_isT0_3 bh_isI0_3 bhCtot AtomEdgeKind.isQEdge
        rw [← bh_sumFin_b2n, ← bh_sumFin_b2n, ← bh_sumFin_b2n, ← sumFin_add]
        apply sumFin_congr; intro h; cases inst.kind h <;> rfl
      have hS00_le_hv : setCard S00 ≤ bh_hv inst v1 := by
        unfold bh_bTot at hdeg hTC
        omega
      rw [h0, Nat.add_zero]
      omega
    | inr hq_ge2 =>
      -- **Case B2:** `m0 ≥ 1, q ≥ 2`
      let pTil := bh_liftPartIsolateV1 v1 pSub
      have hnp_til : numParts pTil = q + 1 := bh_numParts_liftPartIsolateV1 (by omega) v1 pSub
      have hH_eq : setCard (fun h => bh_isH0Plus inst h &&
            (crossesPart (incDropV1 v1 inst.inc) pSub h || ((List.finRange k).any S0 && inst.inc h v1))) =
          eCross1 inst.inc (bh_isH0Plus inst) pTil := by
        rw [hany_T]; unfold setCard eCross1
        apply countP_congr; intro h _
        dsimp only [pTil]
        rw [bh_crossesPart_liftPartIsolateV1 v1 inst.inc pSub (bh_inc_card_ge_two inst h), Bool.true_and]
      have hstar := bh_cut_identity_star_ge2 inst (p := pTil) (by omega)
      rw [hnp_til] at hstar
      have hq1_L : (q + 1 - 1) * L = q * L := rfl
      rw [hq1_L] at hstar
      have hcut_le3 : bh_cutSumH0Plus inst pTil ≤ 3 * eCross1 inst.inc (bh_isH0Plus inst) pTil := by
        rw [bh_cutSumH0Plus_eq_partsHit]; unfold eCross1
        rw [← bh_listSum_ite_const _ _ 3, ← bh_sumFin_eq_listSum]
        apply sumFin_le; intro h
        cases (bh_isH0Plus inst h && crossesPart inst.inc pTil h)
        · simp
        · simp only [↓reduceIte]
          have h1 := bh_partsHit_le_card inst.inc pTil h
          have hc := inst.inc_card h
          cases hkd : inst.kind h <;> rw [hkd] at hc <;> dsimp only at hc <;> omega
      have heQ_til : eCross1 inst.inc (bh_isQ inst) pTil = sumFin k (fun i => ci i + eQi' i) := by
        rw [sumFin_add, hci_sum, heQ'_sum]
        have h1 : eCross1 inst.inc (bh_isQ inst) pTil =
            (List.finRange M).countP (fun h => bh_isQ inst h && (crossesPart (incDropV1 v1 inst.inc) pSub h || inst.inc h v1)) := by
          unfold eCross1; apply countP_congr; intro h _
          dsimp only [pTil]
          rw [bh_crossesPart_liftPartIsolateV1 v1 inst.inc pSub (bh_inc_card_ge_two inst h)]
        rw [h1, countP_add_diff _ (fun h => inst.inc h v1) (List.finRange M)]
        have ha : (List.finRange M).countP (fun h => (bh_isQ inst h && (crossesPart (incDropV1 v1 inst.inc) pSub h || inst.inc h v1)) && inst.inc h v1) =
            inst.totalQ v1 := by
          unfold ChildAtomInstance.totalQ bh_isQ; apply countP_congr; intro h _
          cases (inst.kind h).isQEdge <;> cases crossesPart (incDropV1 v1 inst.inc) pSub h <;> cases inst.inc h v1 <;> rfl
        have hb : (List.finRange M).countP (fun h => (bh_isQ inst h && (crossesPart (incDropV1 v1 inst.inc) pSub h || inst.inc h v1)) && !inst.inc h v1) =
            eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub := by
          unfold eCross1; apply countP_congr; intro h _
          dsimp only
          cases bh_isQ inst h <;> cases crossesPart (incDropV1 v1 inst.inc) pSub h <;> cases inst.inc h v1 <;> rfl
        rw [ha, hb]
      let K00 : Fin k → Bool := fun i => S0 i && !J i && decide (ci i + eQi' i = 0)
      let K01 : Fin k → Bool := fun i => S0 i && !J i && decide (0 < ci i + eQi' i)
      have hm0_split : m0 ≤ setCard K00 + setCard K01 + setCard J := by
        unfold m0 setCard
        rw [← bh_sumFin_b2n, ← bh_sumFin_b2n, ← bh_sumFin_b2n, ← bh_sumFin_b2n, ← sumFin_add, ← sumFin_add]
        apply sumFin_le; intro i
        unfold K00 K01 b2n
        cases S0 i
        · simp
        · cases J i
          · cases Nat.eq_zero_or_pos (ci i + eQi' i) with
            | inl hz => simp [hz]
            | inr hp =>
              simp [hp]
          · simp
      have hK00_ub : sumFin k (fun i => ci i + eQi' i) + setCard K00 ≤ L - (k - 2) := by
        have hgl := bh_global_balance_star0 inst
        rw [← bh_color_sum_eq_global inst] at hgl
        apply Nat.le_trans _ hgl
        unfold setCard; rw [← bh_sumFin_b2n, ← sumFin_add]
        apply sumFin_le; intro i
        have hle_i := hci_eQi_le i
        have hpos_i := inst.color_used_pos i
        rw [bh_sumFin_eq_listSum]
        unfold K00 b2n
        cases h0 : (S0 i && !J i && decide (ci i + eQi' i = 0))
        · simp; omega
        · have hz : ci i + eQi' i = 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp h0).2
          rw [hz]; simp only [↓reduceIte, Nat.zero_add]; exact hpos_i
      have hK01_lb : setCard K01 ≤
          sumFin k (fun i => if S0 i then ci i else 0) +
          sumFin k (fun i => if !J i then eQi' i else 0) := by
        unfold setCard; rw [← bh_sumFin_b2n, ← sumFin_add]
        apply sumFin_le; intro i
        unfold K01 b2n
        cases S0 i <;> cases J i
        · simp
        · simp
        · cases hp : decide (0 < ci i + eQi' i)
          · simp
          · have := of_decide_eq_true hp; simp; omega
        · simp
      have hqL : q * L = (q - 1) * L + L := by
        calc q * L = ((q - 1) + 1) * L := by congr 1; omega
          _ = (q - 1) * L + 1 * L := Nat.add_mul _ _ _
          _ = (q - 1) * L + L := by rw [Nat.one_mul]
      have hqL_ge : 3 * (k * (q - 1)) + k + 3 ≤ (q - 1) * L := by
        have h1 := Nat.mul_le_mul_left (q - 1) hL4_3
        have hl : (q - 1) * (4 * k + 3) = 3 * (k * (q - 1)) + k * (q - 1) + 3 * (q - 1) := by
          rw [Nat.mul_add, Nat.mul_comm (q - 1) (4 * k), Nat.mul_assoc 4 k (q - 1),
              Nat.mul_comm (q - 1) 3]
          omega
        have hk1 : k ≤ k * (q - 1) := by
          have := Nat.mul_le_mul_left k (by omega : 1 ≤ q - 1); rwa [Nat.mul_one] at this
        rw [hl] at h1; omega
      rw [hH_eq]
      rw [heQ_til] at hstar
      omega

private def bh_max3 (a b c : Nat) : Nat :=
  if a ≤ b then (if b ≤ c then c else b) else (if a ≤ c then c else a)

private theorem bh_le_max3_1 (a b c : Nat) : a ≤ bh_max3 a b c := by
  unfold bh_max3; split <;> split <;> omega

private theorem bh_le_max3_2 (a b c : Nat) : b ≤ bh_max3 a b c := by
  unfold bh_max3; split <;> split <;> omega

private theorem bh_le_max3_3 (a b c : Nat) : c ≤ bh_max3 a b c := by
  unfold bh_max3; split <;> split <;> omega

/-- **Step 5.2.1 (Deficit & Base Extension on `\widetilde{M}_{v_1}` with Standard Weights `z`):**
    Produces `y1 ≤ z` in `P_indep(\widetilde{M}_{v_1})` extended to `y ∈ P_base(\widetilde{M}_{v_1})`
    with `L * ∑(y - y1) ≤ max(k*(L - A1), k*(L - A1) + k*C' - L, k*Ctot - L)`. -/
private theorem bh_vertexDel_deficit_and_base {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hk : 26 ≤ k) (hL_lo : 124 * k ≤ 25 * L) (hn' : 3 ≤ n')
    (v1 : Fin n') (hv1_deg : inst.vertexDeg v1 = L)
    (hrank : (vertexDeletionMatroid hn' v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc).rank setUniv =
      k * (n' - 1)) :
    let A1 := 2 * inst.bUsed v1 + inst.totalQ v1
    let C' := (List.finRange M).countP (fun h => bh_isQ inst h && !inst.inc h v1)
    let defNum := bh_max3 (k * (L - A1)) (k * (L - A1) + k * C' - L) (k * bhCtot inst - L)
    let z : Fin M → Q := fun h => Q.ofNat (bhStdWeightNum inst h) / Q.ofNat L
    ∃ y1 y : Fin M → Q,
      InIndepPolytope (vertexDeletionMatroid hn' v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc) y1 ∧
      InBasePolytope (vertexDeletionMatroid hn' v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc) y ∧
      (∀ h : Fin M, y1 h ≤ z h) ∧
      (∀ h : Fin M, y1 h ≤ y h) ∧
      sumFinQ M (fun h => y h - y1 h) ≤ Q.ofNat defNum / Q.ofNat L := by
  intro A1 C' defNum z
  have hLpos : 0 < L := by omega
  have hLposQ : (0 : Q) < Q.ofNat L := Q.ofNat_pos hLpos
  have hTC := bh_tight_vertex_TC inst hn' hv1_deg
  have hdeg := bh_vertexDeg_decomp inst v1
  have hA1_lt : A1 < L := by unfold A1; unfold bh_bTot at hTC; omega
  have hz0 : ∀ h : Fin M, (0 : Q) ≤ z h := fun h =>
    Q.div_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _)
  have hz1 : ∀ h : Fin M, z h ≤ (1 : Q) := fun h => by
    unfold z; rw [Q.div_le_iff hLposQ, Q.one_mul]
    apply Q.ofNat_le_ofNat.mpr
    unfold bhStdWeightNum; cases inst.kind h <;> dsimp only <;> omega
  apply vertexDeletion_polymatroid_extend hn' v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc
    hrank z hz0 hz1 (Q.ofNat defNum / Q.ofNat L)
  intro P S0
  -- Convert `sumSubsetQ z (vertexDelActive ...)` into `Q.ofNat (...) / Q.ofNat L`
  have hsum_div : ∀ (S : Fin M → Bool),
      sumSubsetQ z S =
      Q.ofNat (sumFin M (fun h => if S h then bhStdWeightNum inst h else 0)) / Q.ofNat L := by
    intro S
    unfold sumSubsetQ z
    rw [← sumFinQ_ofNat, Q.div_eq_mul_inv, ← bh_sumFinQ_mul_right]
    apply sumFinQ_congr; intro h
    cases S h
    · simp only [Bool.false_eq_true, ↓reduceIte, Q.ofNat_zero, Q.zero_mul]
    · simp only [↓reduceIte, Q.div_eq_mul_inv]
  have hsum_eq : sumSubsetQ z (vertexDelActive v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc P S0) =
      Q.ofNat (sumFin M (fun h => if vertexDelActive v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc P S0 h
        then bhStdWeightNum inst h else 0)) / Q.ofNat L := hsum_div _
  -- Suffices pure-`Nat` inequality: `(m0 + ∑ (|P_i| - 1)) * L ≤ ∑_{h ∈ E_act} wt(h) + defNum`!
  suffices hnat : (setCard S0 + sumFin k (fun i => numParts (P i) - 1)) * L ≤
      sumFin M (fun h => if vertexDelActive v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc P S0 h
        then bhStdWeightNum inst h else 0) + defNum by
    rw [hsum_eq]
    have hq := Q.ofNat_le_ofNat.mpr hnat
    rw [Q.ofNat_mul, Q.ofNat_add _ defNum] at hq
    have hdiv : Q.ofNat (setCard S0 + sumFin k (fun i => numParts (P i) - 1)) ≤
        Q.ofNat (sumFin M (fun h => if vertexDelActive v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc P S0 h
          then bhStdWeightNum inst h else 0)) / Q.ofNat L +
        Q.ofNat defNum / Q.ofNat L := by
      rw [Q.div_eq_mul_inv, Q.div_eq_mul_inv, ← Q.right_distrib, ← Q.div_eq_mul_inv, Q.le_div_iff hLposQ]
      exact hq
    have hsub := Q.add_le_add_right hdiv
      (-(Q.ofNat (sumFin M (fun h => if vertexDelActive v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc P S0 h
        then bhStdWeightNum inst h else 0)) / Q.ofNat L))
    rw [← Q.sub_eq_add_neg, Q.add_comm _ (Q.ofNat defNum / Q.ofNat L),
        Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hsub
    exact hsub
  -- Split `sumFin M (if vertexDelActive then wt else 0)` via `vertexDelActive_sumSubsetQ_eq`!
  have hwt_split :
      sumFin M (fun h => if bh_isH0Plus inst h &&
        (crossesPart (incDropV1 v1 inst.inc) (meetPart P) h ||
          ((List.finRange k).any S0 && inst.inc h v1)) then bhStdWeightNum inst h else 0) +
      sumFin k (fun i =>
        sumFin M (fun h => if bh_isEi inst i h && inst.inc h v1 && S0 i then bhStdWeightNum inst h else 0) +
        sumFin M (fun h => if bh_isEi inst i h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) (P i) h
          then bhStdWeightNum inst h else 0)) =
      sumFin M (fun h => if vertexDelActive v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc P S0 h
        then bhStdWeightNum inst h else 0) := by
    have hQeq := vertexDelActive_sumSubsetQ_eq v1 (bh_isH0Plus inst) (bh_isEi inst)
      (bh_disj_H inst) (bh_disj_E inst) inst.inc z P S0
    rw [hsum_div, hsum_div] at hQeq
    have hsumFinQ_div :
        sumFinQ k (fun i =>
          sumSubsetQ z (fun h => bh_isEi inst i h && inst.inc h v1 && S0 i) +
          sumSubsetQ z (fun h => bh_isEi inst i h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) (P i) h)) =
        Q.ofNat (sumFin k (fun i =>
          sumFin M (fun h => if bh_isEi inst i h && inst.inc h v1 && S0 i then bhStdWeightNum inst h else 0) +
          sumFin M (fun h => if bh_isEi inst i h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) (P i) h
            then bhStdWeightNum inst h else 0))) / Q.ofNat L := by
      rw [← sumFinQ_ofNat, Q.div_eq_mul_inv, ← bh_sumFinQ_mul_right]
      apply sumFinQ_congr; intro i
      rw [hsum_div, hsum_div, Q.ofNat_add, Q.right_distrib, ← Q.div_eq_mul_inv, ← Q.div_eq_mul_inv]
    rw [hsumFinQ_div, Q.div_eq_mul_inv, Q.div_eq_mul_inv, Q.div_eq_mul_inv, ← Q.right_distrib, ← Q.ofNat_add] at hQeq
    have hLneQ : Q.ofNat L ≠ 0 := (Q.ne_of_lt hLposQ).symm
    have hmul := congrArg (· * Q.ofNat L) hQeq
    rw [Q.mul_assoc, Q.mul_assoc, Q.inv_mul_cancel hLneQ, Q.mul_one, Q.mul_one] at hmul
    exact (Q.ofNat_inj.mp hmul).symm
  rw [← hwt_split]
  let pSub := meetPart P
  let q := numParts pSub
  have hq_pos : 1 ≤ q := bh_numParts_pos (by omega : 0 < n' - 1) pSub
  let m0 := setCard S0
  have hm0_le : m0 ≤ k := setCard_le_n S0
  change (m0 + sumFin k (fun i => numParts (P i) - 1)) * L ≤
    sumFin M (fun h => if bh_isH0Plus inst h &&
      (crossesPart (incDropV1 v1 inst.inc) pSub h || ((List.finRange k).any S0 && inst.inc h v1))
      then bhStdWeightNum inst h else 0) +
    sumFin k (fun i =>
      sumFin M (fun h => if bh_isEi inst i h && inst.inc h v1 && S0 i then bhStdWeightNum inst h else 0) +
      sumFin M (fun h => if bh_isEi inst i h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) (P i) h
        then bhStdWeightNum inst h else 0)) + defNum
  let J : Fin k → Bool := fun i => decide (numParts (P i) < q)
  have hparts_le : sumFin k (fun i => numParts (P i) - 1) + setCard J ≤ k * (q - 1) := by
    unfold setCard; rw [← bh_sumFin_b2n, ← sumFin_add]
    have hle : sumFin k (fun i => (numParts (P i) - 1) + b2n (J i)) ≤ sumFin k (fun _ => q - 1) := by
      apply sumFin_le; intro i
      have hpos_i : 1 ≤ numParts (P i) := bh_numParts_pos (by omega : 0 < n' - 1) (P i)
      have hle_i : numParts (P i) ≤ q := numParts_le_meetPart P i
      unfold J b2n
      cases hlt : decide (numParts (P i) < q)
      · simp; omega
      · have := of_decide_eq_true hlt; simp; omega
    rw [bh_sumFin_const] at hle; exact hle
  let ci : Fin k → Nat := fun i => (List.finRange M).countP (fun h => bh_isEi inst i h && inst.inc h v1)
  let eQi' : Fin k → Nat := fun i => eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isEi inst i h && !inst.inc h v1) pSub
  have ⟨hC'_eq, hci_sum, heQ'_sum, heQ'_le_C', _, _⟩ := bh_color_Q_splits inst v1 pSub
  change inst.totalQ v1 + C' = bhCtot inst at hC'_eq
  change sumFin k ci = inst.totalQ v1 at hci_sum
  change sumFin k eQi' = eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub at heQ'_sum
  change eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub ≤ C' at heQ'_le_C'
  have hE_wt_lb :
      k * sumFin k (fun i => if S0 i then ci i else 0) +
      k * sumFin k (fun i => if !J i then eQi' i else 0) ≤
      sumFin k (fun i =>
        sumFin M (fun h => if bh_isEi inst i h && inst.inc h v1 && S0 i then bhStdWeightNum inst h else 0) +
        sumFin M (fun h => if bh_isEi inst i h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) (P i) h
          then bhStdWeightNum inst h else 0)) := by
    rw [bh_sumFin_eq_listSum, bh_sumFin_eq_listSum, ← listSum_mul_left, ← listSum_mul_left,
        ← bh_sumFin_eq_listSum, ← bh_sumFin_eq_listSum, ← sumFin_add]
    apply sumFin_le; intro i
    have h1 : k * (if S0 i then ci i else 0) =
        sumFin M (fun h => if bh_isEi inst i h && inst.inc h v1 && S0 i then bhStdWeightNum inst h else 0) := by
      unfold ci
      cases hSi : S0 i
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Bool.and_false]
        exact (sumFin_zero M).symm
      · simp only [↓reduceIte, Bool.and_true]
        rw [← bh_listSum_ite_const _ _ k, ← bh_sumFin_eq_listSum]
        apply sumFin_congr; intro h
        cases hEi : bh_isEi inst i h
        · simp
        · rw [bh_stdWeightNum_of_isEi inst hEi]
    have h2 : k * (if !J i then eQi' i else 0) ≤
        sumFin M (fun h => if bh_isEi inst i h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) (P i) h
          then bhStdWeightNum inst h else 0) := by
      cases hJi : J i
      · simp only [Bool.not_false, ↓reduceIte]
        have hnotlt : ¬ (numParts (P i) < q) := fun hlt => by
          have ht : J i = true := decide_eq_true hlt; rw [ht] at hJi; cases hJi
        have hle_i : numParts (P i) ≤ q := numParts_le_meetPart P i
        have heq_i : numParts (P i) = q := by omega
        unfold eQi' eCross1
        rw [← bh_listSum_ite_const _ _ k, ← bh_sumFin_eq_listSum]
        apply sumFin_le; intro h
        dsimp only [pSub]
        rw [bh_crossesPart_eq_meetPart_of_numParts_eq (incDropV1 v1 inst.inc) P heq_i h]
        by_cases hEi : bh_isEi inst i h = true
        · rw [bh_stdWeightNum_of_isEi inst hEi]
          exact Nat.le_refl _
        · have hEf : bh_isEi inst i h = false := by
            cases hb : bh_isEi inst i h
            · rfl
            · exact absurd hb hEi
          simp only [hEf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact Nat.zero_le _
      · exact Nat.zero_le _
    omega
  have hdef1 : k * (L - A1) ≤ defNum := bh_le_max3_1 _ _ _
  have hdef2 : k * (L - A1) + k * C' - L ≤ defNum := bh_le_max3_2 _ _ _
  have hdef3 : k * bhCtot inst - L ≤ defNum := bh_le_max3_3 _ _ _
  have hkL_split : k * A1 + k * (L - A1) = k * L := by
    rw [← Nat.mul_add]; congr 1; omega
  -- Split on `m0 = 0` vs `0 < m0`, and `q = 1` vs `2 ≤ q`
  cases Nat.eq_zero_or_pos m0 with
  | inl hm0 =>
    have hS0_allF : ∀ i : Fin k, S0 i = false := (setCard_eq_zero_iff S0).mp hm0
    have hany_F : (List.finRange k).any S0 = false := by
      cases ha : (List.finRange k).any S0
      · rfl
      · have ⟨i, _, hi⟩ := List.any_eq_true.mp ha; rw [hS0_allF i] at hi; cases hi
    cases Nat.lt_or_ge q 2 with
    | inl hq_lt2 =>
      -- **Case 1:** `m0 = 0, q = 1`
      have h0 : sumFin k (fun i => numParts (P i) - 1) = 0 :=
        Eq.trans (sumFin_congr (fun i => by
          have hle : numParts (P i) ≤ q := numParts_le_meetPart P i
          omega)) (sumFin_zero k)
      rw [hm0, h0]; simp
    | inr hq_ge2 =>
      -- **Case A:** `m0 = 0, q ≥ 2`
      let a2 := (List.finRange M).countP (fun h =>
        bh_isH0Plus inst h && !bh_isH0_3 inst h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) pSub h)
      let a3 := (List.finRange M).countP (fun h =>
        bh_isH0_3 inst h && !inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) pSub h)
      let av_cr := (List.finRange M).countP (fun h =>
        bh_isH0_3 inst h && inst.inc h v1 && crossesPart (incDropV1 v1 inst.inc) pSub h)
      have ⟨_, hwt_eq, hcut_gen, hcut_q2⟩ := bh_caseA_cut_ineq inst hn' v1 hv1_deg pSub hq_ge2
      change sumFin M (fun h => if bh_isH0Plus inst h && crossesPart (incDropV1 v1 inst.inc) pSub h
        then bhStdWeightNum inst h else 0) = 2 * k * a2 + 3 * k * (a3 + av_cr) at hwt_eq
      change (q - 2) * L + (2 * bh_bTot inst v1 + inst.totalQ v1) ≤
        2 * a2 + 3 * a3 + av_cr + eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub at hcut_gen
      change q = 2 → 2 * bh_bTot inst v1 + inst.totalQ v1 ≤
        2 * a2 + 2 * a3 + av_cr + eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub at hcut_q2
      have hH_wt : sumFin M (fun h => if bh_isH0Plus inst h &&
            (crossesPart (incDropV1 v1 inst.inc) pSub h || ((List.finRange k).any S0 && inst.inc h v1))
            then bhStdWeightNum inst h else 0) =
          2 * k * a2 + 3 * k * (a3 + av_cr) := by
        rw [hany_F, ← hwt_eq]
        exact sumFin_congr (fun h => by simp)
      have heQ'_split : sumFin k (fun i => if !J i then eQi' i else 0) +
          sumFin k (fun i => if J i then eQi' i else 0) =
          eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub := by
        rw [← heQ'_sum, ← sumFin_add]
        exact sumFin_congr (fun i => by cases J i <;> simp)
      have hA1_le_bTot : A1 ≤ 2 * bh_bTot inst v1 + inst.totalQ v1 := by
        unfold A1 bh_bTot; omega
      have hbase_k : k * (q - 2) * L + k * A1 ≤
          (2 * k * a2 + 3 * k * (a3 + av_cr)) +
          k * sumFin k (fun i => if !J i then eQi' i else 0) +
          k * sumFin k (fun i => if J i then eQi' i else 0) := by
        cases Nat.eq_or_lt_of_le hq_ge2 with
        | inl hq2_eq =>
          have hq2 : q = 2 := hq2_eq.symm
          have hc2 := hcut_q2 hq2
          rw [hq2]; simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
          have h1 : k * A1 ≤ k * (2 * a2 + 2 * a3 + av_cr +
              eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub) :=
            Nat.mul_le_mul_left k (by omega)
          rw [← heQ'_split] at h1
          simp only [Nat.mul_add] at h1
          have ha2 : k * (2 * a2) = 2 * k * a2 := by rw [← Nat.mul_assoc, Nat.mul_comm k 2]
          have ha3 : k * (2 * a3) ≤ 3 * k * a3 := by
            rw [← Nat.mul_assoc, Nat.mul_comm k 2]; exact Nat.mul_le_mul_right a3 (by omega)
          have hav : k * av_cr ≤ 3 * k * av_cr := Nat.mul_le_mul_right av_cr (by omega)
          rw [Nat.mul_add (3 * k)]
          omega
        | inr _ =>
          have h1 := Nat.mul_le_mul_left k (Nat.le_trans (Nat.add_le_add_left hA1_le_bTot _) hcut_gen)
          rw [← heQ'_split] at h1
          simp only [Nat.mul_add] at h1
          have hqL : k * ((q - 2) * L) = k * (q - 2) * L := (Nat.mul_assoc _ _ _).symm
          have ha2 : k * (2 * a2) = 2 * k * a2 := by rw [← Nat.mul_assoc, Nat.mul_comm k 2]
          have ha3 : k * (3 * a3) = 3 * k * a3 := by rw [← Nat.mul_assoc, Nat.mul_comm k 3]
          have hav : k * av_cr ≤ 3 * k * av_cr := Nat.mul_le_mul_right av_cr (by omega)
          rw [Nat.mul_add (3 * k)]
          omega
      have hkqL : k * (q - 1) * L = k * (q - 2) * L + k * L := by
        calc k * (q - 1) * L = (k * ((q - 2) + 1)) * L := by congr 2; omega
          _ = (k * (q - 2) + k) * L := by rw [Nat.mul_add, Nat.mul_one]
          _ = k * (q - 2) * L + k * L := Nat.add_mul _ _ _
      rw [hm0, Nat.zero_add, hH_wt]
      cases Nat.eq_zero_or_pos (setCard J) with
      | inl hJ0 =>
        have hJF : ∀ i, J i = false := (setCard_eq_zero_iff J).mp hJ0
        have hQJ0 : sumFin k (fun i => if J i then eQi' i else 0) = 0 :=
          Eq.trans (sumFin_congr (fun i => by rw [hJF i]; rfl)) (sumFin_zero k)
        rw [hQJ0, Nat.mul_zero, Nat.add_zero] at hbase_k
        have hmul_p : sumFin k (fun i => numParts (P i) - 1) * L ≤ k * (q - 1) * L :=
          Nat.mul_le_mul_right L (by omega)
        omega
      | inr hJpos =>
        have hmul_p : sumFin k (fun i => numParts (P i) - 1) * L + L ≤ k * (q - 1) * L := by
          have h1 : sumFin k (fun i => numParts (P i) - 1) + 1 ≤ k * (q - 1) := by omega
          have h2 := Nat.mul_le_mul_right L h1
          rwa [Nat.add_mul, Nat.one_mul] at h2
        have hQJ_le : k * sumFin k (fun i => if J i then eQi' i else 0) ≤ k * C' :=
          Nat.mul_le_mul_left k (by omega)
        omega
  | inr hm0_pos =>
    have ⟨i0, hi0⟩ := (setCard_pos_iff S0).mp hm0_pos
    have hany_T : (List.finRange k).any S0 = true :=
      List.any_eq_true.mpr ⟨i0, mem_finRange i0, hi0⟩
    cases Nat.lt_or_ge q 2 with
    | inl hq_lt2 =>
      -- **Case B1:** `m0 ≥ 1, q = 1`
      have h0 : sumFin k (fun i => numParts (P i) - 1) = 0 :=
        Eq.trans (sumFin_congr (fun i => by
          have hle : numParts (P i) ≤ q := numParts_le_meetPart P i
          omega)) (sumFin_zero k)
      have hH_wt_ge : 2 * k * bh_hv inst v1 ≤
          sumFin M (fun h => if bh_isH0Plus inst h &&
            (crossesPart (incDropV1 v1 inst.inc) pSub h || ((List.finRange k).any S0 && inst.inc h v1))
            then bhStdWeightNum inst h else 0) := by
        rw [hany_T]; unfold bh_hv
        rw [← bh_listSum_ite_const _ _ (2 * k), ← bh_sumFin_eq_listSum]
        apply sumFin_le; intro h
        cases hH : bh_isH0Plus inst h
        · simp
        · cases hv1 : inst.inc h v1
          · simp
          · simp only [Bool.true_and, Bool.or_true, ↓reduceIte]
            unfold bh_isH0Plus at hH; unfold bhStdWeightNum
            cases hkd : inst.kind h with
            | h0_3 => dsimp only; omega
            | h0_2 => dsimp only; omega
            | i0_3 => dsimp only; omega
            | qEdge _ => rw [hkd] at hH; cases hH
      have hTC_hv : L + 1 ≤ 2 * bh_hv inst v1 + inst.totalQ v1 := by
        unfold bh_bTot at hdeg hTC; omega
      have hk_hv : k * L + k ≤ 2 * k * bh_hv inst v1 + k * inst.totalQ v1 := by
        have h1 := Nat.mul_le_mul_left k hTC_hv
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm k 2] at h1
        exact h1
      rw [h0, Nat.add_zero]
      cases Nat.eq_or_lt_of_le hm0_le with
      | inl hm0_eq =>
        have hS0_allT : ∀ i : Fin k, S0 i = true := by
          intro i
          cases hSi : S0 i
          · exfalso
            have hrem := countP_remove_one S0 (noDup_finRange k) (mem_finRange i)
            rw [hSi] at hrem; unfold b2n at hrem; simp at hrem
            have hle := countP_le_length (fun x => (x != i) && S0 x) (List.finRange k)
            have hlt : (List.finRange k).countP (fun x => (x != i) && S0 x) < k := by
              have := countP_lt_of_imp_strict (fun x => (x != i) && S0 x) (fun _ => true)
                (fun _ _ => rfl) ⟨i, mem_finRange i, rfl, by simp⟩
              rw [countP_eq_length_of_true _ (fun _ => rfl), length_finRange] at this; exact this
            change (List.finRange k).countP (fun x => (x != i) && S0 x) = m0 at hrem
            omega
          · rfl
        have hci_all : sumFin k (fun i => if S0 i then ci i else 0) = inst.totalQ v1 := by
          rw [← hci_sum]; exact sumFin_congr (fun i => by rw [hS0_allT i]; rfl)
        rw [hm0_eq]
        rw [hci_all] at hE_wt_lb
        omega
      | inr hm0_lt =>
        have hmul_m0 : m0 * L + L ≤ k * L := by
          have h1 := Nat.mul_le_mul_right L (by omega : m0 + 1 ≤ k)
          rwa [Nat.add_mul, Nat.one_mul] at h1
        have hcv_le : k * inst.totalQ v1 ≤ k * bhCtot inst :=
          Nat.mul_le_mul_left k (by omega)
        omega
    | inr hq_ge2 =>
      -- **Case B2:** `m0 ≥ 1, q ≥ 2`
      let pTil := bh_liftPartIsolateV1 v1 pSub
      have hnp_til : numParts pTil = q + 1 := bh_numParts_liftPartIsolateV1 (by omega) v1 pSub
      have hH_wt_ge : k * bh_cutSumH0Plus inst pTil ≤
          sumFin M (fun h => if bh_isH0Plus inst h &&
            (crossesPart (incDropV1 v1 inst.inc) pSub h || ((List.finRange k).any S0 && inst.inc h v1))
            then bhStdWeightNum inst h else 0) := by
        rw [hany_T, bh_cutSumH0Plus_eq_partsHit, bh_sumFin_eq_listSum, ← listSum_mul_left, ← bh_sumFin_eq_listSum]
        apply sumFin_le; intro h
        have hcr_til : crossesPart inst.inc pTil h = (crossesPart (incDropV1 v1 inst.inc) pSub h || inst.inc h v1) :=
          bh_crossesPart_liftPartIsolateV1 v1 inst.inc pSub (bh_inc_card_ge_two inst h)
        rw [hcr_til]
        cases hH : bh_isH0Plus inst h
        · simp
        · cases hcr : (crossesPart (incDropV1 v1 inst.inc) pSub h || inst.inc h v1)
          · simp
          · simp only [Bool.true_and, ↓reduceIte]
            have hle := bh_partsHit_le_card inst.inc pTil h
            have hcard := inst.inc_card h
            unfold bh_isH0Plus at hH; unfold bhStdWeightNum
            cases hkd : inst.kind h with
            | h0_3 =>
              rw [hkd] at hcard; dsimp only at hcard ⊢
              rw [hcr]; simp only [↓reduceIte]
              have := Nat.mul_le_mul_left k (by omega : bh_partsHit inst.inc pTil h ≤ 3)
              rwa [Nat.mul_comm k 3] at this
            | h0_2 =>
              rw [hkd] at hcard; dsimp only at hcard ⊢
              rw [hcr]; simp only [↓reduceIte]
              have := Nat.mul_le_mul_left k (by omega : bh_partsHit inst.inc pTil h ≤ 2)
              rwa [Nat.mul_comm k 2] at this
            | i0_3 =>
              rw [hkd] at hcard; dsimp only at hcard ⊢
              rw [hcr]; simp only [↓reduceIte]
              have := Nat.mul_le_mul_left k (by omega : bh_partsHit inst.inc pTil h ≤ 2)
              rwa [Nat.mul_comm k 2] at this
            | qEdge _ => rw [hkd] at hH; cases hH
      have hstar := bh_cut_identity_star_ge2 inst (p := pTil) (by omega)
      rw [hnp_til] at hstar
      have hq1_L : (q + 1 - 1) * L = q * L := rfl
      rw [hq1_L] at hstar
      have heQ_til : eCross1 inst.inc (bh_isQ inst) pTil =
          sumFin k (fun i => if S0 i then ci i else 0) +
          sumFin k (fun i => if !S0 i then ci i else 0) +
          sumFin k (fun i => if !J i then eQi' i else 0) +
          sumFin k (fun i => if J i then eQi' i else 0) := by
        have hsp1 : sumFin k (fun i => if S0 i then ci i else 0) +
            sumFin k (fun i => if !S0 i then ci i else 0) = inst.totalQ v1 := by
          rw [← hci_sum, ← sumFin_add]; exact sumFin_congr (fun i => by cases S0 i <;> simp)
        have hsp2 : sumFin k (fun i => if !J i then eQi' i else 0) +
            sumFin k (fun i => if J i then eQi' i else 0) =
            eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub := by
          rw [← heQ'_sum, ← sumFin_add]; exact sumFin_congr (fun i => by cases J i <;> simp)
        have h1 : eCross1 inst.inc (bh_isQ inst) pTil =
            (List.finRange M).countP (fun h => bh_isQ inst h && (crossesPart (incDropV1 v1 inst.inc) pSub h || inst.inc h v1)) := by
          unfold eCross1; apply countP_congr; intro h _
          dsimp only [pTil]
          rw [bh_crossesPart_liftPartIsolateV1 v1 inst.inc pSub (bh_inc_card_ge_two inst h)]
        rw [h1, countP_add_diff _ (fun h => inst.inc h v1) (List.finRange M)]
        have ha : (List.finRange M).countP (fun h => (bh_isQ inst h && (crossesPart (incDropV1 v1 inst.inc) pSub h || inst.inc h v1)) && inst.inc h v1) =
            inst.totalQ v1 := by
          unfold ChildAtomInstance.totalQ bh_isQ; apply countP_congr; intro h _
          cases (inst.kind h).isQEdge <;> cases crossesPart (incDropV1 v1 inst.inc) pSub h <;> cases inst.inc h v1 <;> rfl
        have hb : (List.finRange M).countP (fun h => (bh_isQ inst h && (crossesPart (incDropV1 v1 inst.inc) pSub h || inst.inc h v1)) && !inst.inc h v1) =
            eCross1 (incDropV1 v1 inst.inc) (fun h => bh_isQ inst h && !inst.inc h v1) pSub := by
          unfold eCross1; apply countP_congr; intro h _
          dsimp only
          cases bh_isQ inst h <;> cases crossesPart (incDropV1 v1 inst.inc) pSub h <;> cases inst.inc h v1 <;> rfl
        rw [ha, hb]; omega
      have hk_star : k * q * L ≤
          k * bh_cutSumH0Plus inst pTil +
          k * sumFin k (fun i => if S0 i then ci i else 0) +
          k * sumFin k (fun i => if !S0 i then ci i else 0) +
          k * sumFin k (fun i => if !J i then eQi' i else 0) +
          k * sumFin k (fun i => if J i then eQi' i else 0) := by
        have h1 := Nat.mul_le_mul_left k hstar
        rw [heQ_til] at h1
        rw [← Nat.mul_assoc k q L] at h1
        simp only [Nat.mul_add] at h1
        omega
      have hkq_eq : k + k * (q - 1) = k * q := by
        calc k + k * (q - 1) = k * 1 + k * (q - 1) := by rw [Nat.mul_one]
          _ = k * (1 + (q - 1)) := (Nat.mul_add _ _ _).symm
          _ = k * q := by congr 1; omega
      have hmiss_le : sumFin k (fun i => if !S0 i then ci i else 0) +
          sumFin k (fun i => if J i then eQi' i else 0) ≤ bhCtot inst := by
        have h1 : sumFin k (fun i => if !S0 i then ci i else 0) ≤ inst.totalQ v1 := by
          rw [← hci_sum]; exact sumFin_le (fun i => by cases S0 i <;> simp)
        have h2 : sumFin k (fun i => if J i then eQi' i else 0) ≤ C' := by
          have : sumFin k (fun i => if J i then eQi' i else 0) ≤ sumFin k eQi' :=
            sumFin_le (fun i => by cases J i <;> simp)
          omega
        omega
      by_cases hfull : m0 = k ∧ setCard J = 0
      · have hS0_allT : ∀ i : Fin k, S0 i = true := by
          intro i
          cases hSi : S0 i
          · exfalso
            have hrem := countP_remove_one S0 (noDup_finRange k) (mem_finRange i)
            rw [hSi] at hrem; unfold b2n at hrem; simp at hrem
            have hlt : (List.finRange k).countP (fun x => (x != i) && S0 x) < k := by
              have := countP_lt_of_imp_strict (fun x => (x != i) && S0 x) (fun _ => true)
                (fun _ _ => rfl) ⟨i, mem_finRange i, rfl, by simp⟩
              rw [countP_eq_length_of_true _ (fun _ => rfl), length_finRange] at this; exact this
            change (List.finRange k).countP (fun x => (x != i) && S0 x) = m0 at hrem
            omega
          · rfl
        have hJF : ∀ i, J i = false := (setCard_eq_zero_iff J).mp hfull.2
        have hz1 : sumFin k (fun i => if !S0 i then ci i else 0) = 0 :=
          Eq.trans (sumFin_congr (fun i => by rw [hS0_allT i]; rfl)) (sumFin_zero k)
        have hz2 : sumFin k (fun i => if J i then eQi' i else 0) = 0 :=
          Eq.trans (sumFin_congr (fun i => by rw [hJF i]; rfl)) (sumFin_zero k)
        rw [hz1, hz2, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at hk_star
        have hmul_le : (m0 + sumFin k (fun i => numParts (P i) - 1)) * L ≤ k * q * L :=
          Nat.mul_le_mul_right L (by omega)
        omega
      · have hlt_kq : m0 + sumFin k (fun i => numParts (P i) - 1) + 1 ≤ k * q := by
          cases Nat.eq_or_lt_of_le hm0_le with
          | inl hm0_eq =>
            have hJpos : 0 < setCard J := by
              cases Nat.eq_zero_or_pos (setCard J) with
              | inl h0 => exact absurd ⟨hm0_eq, h0⟩ hfull
              | inr hp => exact hp
            omega
          | inr hm0_lt => omega
        have hmul_le : (m0 + sumFin k (fun i => numParts (P i) - 1)) * L + L ≤ k * q * L := by
          have h1 := Nat.mul_le_mul_right L hlt_kq
          rwa [Nat.add_mul, Nat.one_mul] at h1
        have hk_miss : k * sumFin k (fun i => if !S0 i then ci i else 0) +
            k * sumFin k (fun i => if J i then eQi' i else 0) ≤ k * bhCtot inst := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hmiss_le
        omega

/-! ## 4. Step 5.2.2 Margin Arithmetic & Unified Branch H Solver (`child_atom_branchH`) -/

private theorem bh_max3_cases (a b c : Nat) :
    bh_max3 a b c = a ∨ bh_max3 a b c = b ∨ bh_max3 a b c = c := by
  unfold bh_max3
  split
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

/-- Pure-`Nat` arithmetic core for Branch H (`G_0(γ, α̃, k) > 0` for `26 ≤ k`,
    `124 * k ≤ 25 * L`, `L < 5 * k`, `21 * L ≤ 25 * A1`). -/
private theorem bh_G0_margin_core (k L bw A1 C' : Nat)
    (hk : 26 ≤ k) (hL_lo : 124 * k ≤ 25 * L) (hL_hi : L < 5 * k)
    (hA1 : 21 * L ≤ 25 * A1) (hbal : 2 * bw + 2 * C' + A1 ≤ 2 * L - 2 * k + 4) :
    10 * (k * L) + L + (2 * L - 6 * k) * bw ≤ 2 * (L * L) + 2 * (k * A1) ∧
    10 * (k * L) + L + (2 * L - 6 * k) * bw + 2 * (k * C') ≤ 2 * (L * L) + 2 * L + 2 * (k * A1) := by
  have h2L6k : 6 * k ≤ 2 * L := by omega
  have hbw_mul : (2 * L - 6 * k) * (2 * bw) + (2 * L - 6 * k) * (2 * C') + (2 * L - 6 * k) * A1 +
      16 * (k * L) + 24 * k ≤
      4 * (L * L) + 12 * (k * k) + 8 * L := by
    have h1 := Nat.mul_le_mul_left (2 * L - 6 * k) hbal
    have hl : (2 * L - 6 * k) * (2 * bw + 2 * C' + A1) =
        (2 * L - 6 * k) * (2 * bw) + (2 * L - 6 * k) * (2 * C') + (2 * L - 6 * k) * A1 := by
      rw [Nat.mul_add, Nat.mul_add]
    have hRsub : (2 * L - 2 * k + 4) + 2 * k = 2 * L + 4 := by omega
    have hr : (2 * L - 6 * k) * (2 * L - 2 * k + 4) + 16 * (k * L) + 24 * k =
        4 * (L * L) + 12 * (k * k) + 8 * L := by
      have hA : (2 * L - 6 * k) * (2 * L - 2 * k + 4) + (2 * L - 6 * k) * (2 * k) =
          (2 * L - 6 * k) * (2 * L + 4) := by rw [← Nat.mul_add, hRsub]
      have hB : (2 * L - 6 * k) * (2 * L + 4) + (6 * k) * (2 * L + 4) = (2 * L) * (2 * L + 4) := by
        rw [← Nat.add_mul, show (2 * L - 6 * k) + 6 * k = 2 * L by omega]
      have hC : (2 * L - 6 * k) * (2 * k) + (6 * k) * (2 * k) = (2 * L) * (2 * k) := by
        rw [← Nat.add_mul, show (2 * L - 6 * k) + 6 * k = 2 * L by omega]
      have h2L2L : (2 * L) * (2 * L + 4) = 4 * (L * L) + 8 * L := by
        rw [Nat.mul_add, Nat.mul_assoc 2 L (2 * L), ← Nat.mul_assoc L 2 L, Nat.mul_comm L 2,
            Nat.mul_assoc 2 L L, ← Nat.mul_assoc 2 2 (L * L)]; omega
      have h6k2L : (6 * k) * (2 * L + 4) = 12 * (k * L) + 24 * k := by
        rw [Nat.mul_add, Nat.mul_assoc 6 k (2 * L), ← Nat.mul_assoc k 2 L, Nat.mul_comm k 2,
            Nat.mul_assoc 2 k L, ← Nat.mul_assoc 6 2 (k * L)]; omega
      have h2L2k : (2 * L) * (2 * k) = 4 * (k * L) := by
        rw [Nat.mul_assoc 2 L (2 * k), ← Nat.mul_assoc L 2 k, Nat.mul_comm L 2,
            Nat.mul_assoc 2 L k, ← Nat.mul_assoc 2 2 (L * k), Nat.mul_comm L k]
      have h6k2k : (6 * k) * (2 * k) = 12 * (k * k) := by
        rw [Nat.mul_assoc 6 k (2 * k), ← Nat.mul_assoc k 2 k, Nat.mul_comm k 2,
            Nat.mul_assoc 2 k k, ← Nat.mul_assoc 6 2 (k * k)]
      omega
    rw [hl] at h1; omega
  have hbw_2 : (2 * L - 6 * k) * (2 * bw) = 2 * ((2 * L - 6 * k) * bw) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 * L - 6 * k) 2, Nat.mul_assoc]
  have hC'_ge : 4 * (k * C') ≤ (2 * L - 6 * k) * (2 * C') := by
    have h1 := Nat.mul_le_mul_right (2 * C') (by omega : 2 * k ≤ 2 * L - 6 * k)
    have hl : 2 * k * (2 * C') = 4 * (k * C') := by
      rw [Nat.mul_assoc 2 k (2 * C'), ← Nat.mul_assoc k 2 C', Nat.mul_comm k 2,
          Nat.mul_assoc 2 k C', ← Nat.mul_assoc 2 2 (k * C')]
    rw [hl] at h1; exact h1
  have hA1_comb : (2 * L - 6 * k) * A1 + 4 * (k * A1) = 2 * ((L - k) * A1) := by
    have h1 : (2 * L - 6 * k) + 4 * k = 2 * (L - k) := by omega
    calc (2 * L - 6 * k) * A1 + 4 * (k * A1)
        = (2 * L - 6 * k) * A1 + (4 * k) * A1 := by rw [Nat.mul_assoc]
      _ = ((2 * L - 6 * k) + 4 * k) * A1 := (Nat.add_mul _ _ _).symm
      _ = (2 * (L - k)) * A1 := by rw [h1]
      _ = 2 * ((L - k) * A1) := Nat.mul_assoc 2 (L - k) A1
  have h25_A1 : 42 * (L * L) ≤ 25 * (2 * ((L - k) * A1)) + 42 * (k * L) := by
    have h1 := Nat.mul_le_mul_left (2 * (L - k)) hA1
    have hr : 2 * (L - k) * (25 * A1) = 25 * (2 * ((L - k) * A1)) := by
      rw [Nat.mul_assoc 2 (L - k) (25 * A1), ← Nat.mul_assoc (L - k) 25 A1,
          Nat.mul_comm (L - k) 25, Nat.mul_assoc 25 (L - k) A1,
          ← Nat.mul_assoc 2 25 ((L - k) * A1), Nat.mul_comm 2 25, Nat.mul_assoc 25 2 ((L - k) * A1)]
    have hl : 2 * (L - k) * (21 * L) + 42 * (k * L) = 42 * (L * L) := by
      calc 2 * (L - k) * (21 * L) + 42 * (k * L)
          = (L - k) * (42 * L) + k * (42 * L) := by
              have ha : 2 * (L - k) * (21 * L) = (L - k) * (42 * L) := by
                rw [Nat.mul_assoc 2 (L - k) (21 * L), Nat.mul_comm 2 ((L - k) * (21 * L)),
                    Nat.mul_assoc (L - k) (21 * L) 2, Nat.mul_comm (21 * L) 2, ← Nat.mul_assoc 2 21 L]
              have hb : 42 * (k * L) = k * (42 * L) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 42 k, Nat.mul_assoc]
              rw [ha, hb]
        _ = ((L - k) + k) * (42 * L) := (Nat.add_mul _ _ _).symm
        _ = L * (42 * L) := by rw [show (L - k) + k = L by omega]
        _ = 42 * (L * L) := by rw [← Nat.mul_assoc, Nat.mul_comm L 42, Nat.mul_assoc]
    rw [hr] at h1; omega
  have hG0_quad : 142 * (k * L) + 300 * (k * k) + 250 * L ≤ 42 * (L * L) + 600 * k := by
    have h42_142 : 1658 * k ≤ 25 * (42 * L - 142 * k) := by omega
    have hprod := Nat.mul_le_mul hL_lo h42_142
    have hl : 124 * k * (1658 * k) = 205592 * (k * k) := by
      rw [Nat.mul_assoc 124 k (1658 * k), ← Nat.mul_assoc k 1658 k, Nat.mul_comm k 1658,
          Nat.mul_assoc 1658 k k, ← Nat.mul_assoc 124 1658 (k * k)]
    have hr : 25 * L * (25 * (42 * L - 142 * k)) + 625 * (142 * (k * L)) = 625 * (42 * (L * L)) := by
      have h1 : 25 * L * (25 * (42 * L - 142 * k)) = 625 * (L * (42 * L - 142 * k)) := by
        rw [Nat.mul_assoc 25 L (25 * (42 * L - 142 * k)), ← Nat.mul_assoc L 25 (42 * L - 142 * k),
            Nat.mul_comm L 25, Nat.mul_assoc 25 L (42 * L - 142 * k),
            ← Nat.mul_assoc 25 25 (L * (42 * L - 142 * k))]
      have h2 : L * (42 * L - 142 * k) + 142 * (k * L) = 42 * (L * L) := by
        calc L * (42 * L - 142 * k) + 142 * (k * L)
            = L * (42 * L - 142 * k) + L * (142 * k) := by
                congr 1; rw [Nat.mul_comm L (142 * k), Nat.mul_assoc]
          _ = L * ((42 * L - 142 * k) + 142 * k) := (Nat.mul_add _ _ _).symm
          _ = L * (42 * L) := by rw [show (42 * L - 142 * k) + 142 * k = 42 * L by omega]
          _ = 42 * (L * L) := by rw [← Nat.mul_assoc, Nat.mul_comm L 42, Nat.mul_assoc]
      rw [h1, ← Nat.mul_add 625, h2]
    have hkk : 26 * k ≤ k * k := Nat.mul_le_mul_right k hk
    rw [hl] at hprod
    omega
  constructor <;> omega

private theorem bh_stdWeightSum_ub_general {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    {w : Fin n'} (hdeg : inst.vertexDeg w = L) :
    bhStdWeightSum inst w + 6 * (k * inst.bUsed w) + 6 * (k * inst.b2FreeAt w) +
      5 * (k * inst.totalQ w) ≤ 6 * (k * L) := by
  have hsum_le : bhStdWeightSum inst w ≤ 6 * (k * bh_hv inst w) + k * inst.totalQ w := by
    unfold bhStdWeightSum bh_hv ChildAtomInstance.totalQ
    rw [← Nat.mul_assoc 6 k, ← bh_listSum_ite_const _ _ (6 * k), ← bh_listSum_ite_const _ _ k,
        ← bh_sumFin_eq_listSum, ← bh_sumFin_eq_listSum, ← sumFin_add]
    apply sumFin_le; intro h
    unfold bhEdgeWeight bhStdWeightNum bh_isH0Plus
    cases hkd : inst.kind h with
    | h0_3 =>
      dsimp only [AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge]
      cases inst.inc h w <;> simp <;> omega
    | h0_2 =>
      dsimp only [AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge]
      cases inst.inc h w <;> simp <;> omega
    | i0_3 =>
      dsimp only [AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge]
      cases inst.inc h w <;> simp <;> omega
    | qEdge _ =>
      dsimp only [AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge]
      cases inst.inc h w <;> simp
  have hvd := bh_vertexDeg_decomp inst w
  unfold bh_bTot at hvd
  have hmul : 6 * (k * bh_hv inst w) + 6 * (k * inst.bUsed w) + 6 * (k * inst.b2FreeAt w) +
      6 * (k * inst.totalQ w) = 6 * (k * L) := by
    have hsumL : bh_hv inst w + inst.bUsed w + inst.b2FreeAt w + inst.totalQ w = L := by omega
    calc 6 * (k * bh_hv inst w) + 6 * (k * inst.bUsed w) + 6 * (k * inst.b2FreeAt w) +
          6 * (k * inst.totalQ w)
        = 6 * (k * (bh_hv inst w + inst.bUsed w + inst.b2FreeAt w + inst.totalQ w)) := by
            simp only [Nat.mul_add]
      _ = 6 * (k * L) := congrArg (fun x => 6 * (k * x)) hsumL
  omega

private theorem bh_mul_TLP_identity {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hk : 3 ≤ k) (hL4 : 4 * k ≤ L) (w : Fin n')
    (hTC : 2 * inst.bUsed w + inst.totalQ w ≤ L - 1) :
    L * bhTLP inst w + 2 * (k * L) + 2 * (L * inst.bUsed w) + L * inst.totalQ w +
      L * (if 0 < inst.totalQ w then 1 else 0) = 2 * (L * L) := by
  have heta : (if 0 < inst.totalQ w then 1 else 0) ≤ 1 := by split <;> omega
  have hsum : bhTLP inst w + 2 * k + 2 * inst.bUsed w + inst.totalQ w +
      (if 0 < inst.totalQ w then 1 else 0) = 2 * L := by
    unfold bhTLP; omega
  have h1 := congrArg (L * ·) hsum
  simp only [Nat.mul_add] at h1
  have h2k : L * (2 * k) = 2 * (k * L) := by
    rw [← Nat.mul_assoc, Nat.mul_comm L 2, Nat.mul_assoc, Nat.mul_comm L k]
  have h2b : L * (2 * inst.bUsed w) = 2 * (L * inst.bUsed w) := by
    rw [← Nat.mul_assoc, Nat.mul_comm L 2, Nat.mul_assoc]
  have h2L : L * (2 * L) = 2 * (L * L) := by
    rw [← Nat.mul_assoc, Nat.mul_comm L 2, Nat.mul_assoc]
  rw [h2k, h2b, h2L] at h1
  exact h1

/-- **Step 5.2 Unified Branch H Solver (`child_atom_branchH`):**
    Solves any `n' ≥ 3` child atom in Branch H (`21 * L ≤ 25 * (2 * b1 + c_v1)`) under
    `26 ≤ k`, odd `L` with `124 * k ≤ 25 * L` and `L < 5 * k`, and `(W-ok)` for `w ∈ V_tight \ {v1}`. -/
theorem child_atom_branchH {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hk : 26 ≤ k) (hodd : L % 2 = 1) (hL_lo : 124 * k ≤ 25 * L) (hL_hi : L < 5 * k)
    (hn' : 3 ≤ n')
    (v1 : Fin n') (hv1_deg : inst.vertexDeg v1 = L)
    (hWok : ∀ w : Fin n', inst.vertexDeg w = L → inst.b2FreeAt w < k - 2 → w ≠ v1 →
      bhStdWeightSum inst w + 2 * (if L < k * bhCtot inst then k * bhCtot inst - L else 0) ≤
        L * bhTLP inst w)
    (halpha : 21 * L ≤ 25 * (2 * inst.bUsed v1 + inst.totalQ v1)) :
    Nonempty (ChildAtomSolution k L n' M inst) := by
  have hk3 : 3 ≤ k := by omega
  have hL4 : 4 * k ≤ L := by omega
  have hLpos : 0 < L := by omega
  have hLposQ : (0 : Q) < Q.ofNat L := Q.ofNat_pos hLpos
  have hrank := bh_vertexDel_fullRank inst hk hL_lo hn' v1 hv1_deg halpha
  let A1 := 2 * inst.bUsed v1 + inst.totalQ v1
  let C' := (List.finRange M).countP (fun h => bh_isQ inst h && !inst.inc h v1)
  let defNum := bh_max3 (k * (L - A1)) (k * (L - A1) + k * C' - L) (k * bhCtot inst - L)
  let z : Fin M → Q := fun h => Q.ofNat (bhStdWeightNum inst h) / Q.ofNat L
  have ⟨y1, y, _, hy_base, hy1_le_z, hy1_le_y, hy_def⟩ :=
    bh_vertexDel_deficit_and_base inst hk hL_lo hn' v1 hv1_deg hrank
  change ∀ h : Fin M, y1 h ≤ z h at hy1_le_z
  change sumFinQ M (fun h => y h - y1 h) ≤ Q.ofNat defNum / Q.ofNat L at hy_def
  let Mat := vertexDeletionMatroid hn' v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc
  let W : Fin M → Fin n' → Nat := bhEdgeWeight inst
  let W_act : Fin n' → Bool := fun w =>
    decide (inst.vertexDeg w = L) && decide (inst.b2FreeAt w < k - 2) && (w != v1)
  let evenV : Fin n' → Bool := fun w => decide (inst.totalQ w = 0)
  let T : Fin n' → Nat := bhTLP inst
  -- Rounding precondition 1: `∑_v W h v ≤ 6`
  have hW_sum : ∀ h : Fin M, sumFin n' (fun v => W h v) ≤ 6 := by
    intro h
    have hcard := inst.inc_card h
    unfold W bhEdgeWeight
    cases hkd : inst.kind h with
    | h0_3 =>
      rw [hkd] at hcard; dsimp only at hcard
      have h1 : sumFin n' (fun v => if (AtomEdgeKind.h0_3 : AtomEdgeKind k).isH0Plus && inst.inc h v then 2
          else if (AtomEdgeKind.h0_3 : AtomEdgeKind k).isQEdge && inst.inc h v then 1 else 0) =
          2 * setCard (inst.inc h) := by
        unfold setCard
        rw [bh_sumFin_eq_listSum, ← bh_listSum_ite_const (List.finRange n') (inst.inc h) 2]
        exact listSum_congr _ (fun v _ => by cases inst.inc h v <;> rfl)
      rw [h1, hcard]; omega
    | h0_2 =>
      rw [hkd] at hcard; dsimp only at hcard
      have h1 : sumFin n' (fun v => if (AtomEdgeKind.h0_2 : AtomEdgeKind k).isH0Plus && inst.inc h v then 2
          else if (AtomEdgeKind.h0_2 : AtomEdgeKind k).isQEdge && inst.inc h v then 1 else 0) =
          2 * setCard (inst.inc h) := by
        unfold setCard
        rw [bh_sumFin_eq_listSum, ← bh_listSum_ite_const (List.finRange n') (inst.inc h) 2]
        exact listSum_congr _ (fun v _ => by cases inst.inc h v <;> rfl)
      rw [h1, hcard]; omega
    | i0_3 =>
      rw [hkd] at hcard; dsimp only at hcard
      have h1 : sumFin n' (fun v => if (AtomEdgeKind.i0_3 : AtomEdgeKind k).isH0Plus && inst.inc h v then 2
          else if (AtomEdgeKind.i0_3 : AtomEdgeKind k).isQEdge && inst.inc h v then 1 else 0) =
          2 * setCard (inst.inc h) := by
        unfold setCard
        rw [bh_sumFin_eq_listSum, ← bh_listSum_ite_const (List.finRange n') (inst.inc h) 2]
        exact listSum_congr _ (fun v _ => by cases inst.inc h v <;> rfl)
      rw [h1, hcard]; omega
    | qEdge j =>
      rw [hkd] at hcard; dsimp only at hcard
      have h1 : sumFin n' (fun v => if (AtomEdgeKind.qEdge j).isH0Plus && inst.inc h v then 2
          else if (AtomEdgeKind.qEdge j).isQEdge && inst.inc h v then 1 else 0) = setCard (inst.inc h) := by
        rw [bh_sumFin_eq_listSum]; unfold setCard
        have h2 := bh_listSum_ite_const (List.finRange n') (inst.inc h) 1
        rw [Nat.one_mul] at h2; rw [← h2]
        exact listSum_congr _ (fun v _ => by cases inst.inc h v <;> rfl)
      rw [h1, hcard]; omega
  -- Rounding precondition 2: evenness when `totalQ w = 0`
  have hW_even : ∀ w : Fin n', W_act w = true → evenV w = true →
      T w % 2 = 0 ∧ ∀ h : Fin M, W h w % 2 = 0 := by
    intro w _ hev
    have hc0 : inst.totalQ w = 0 := of_decide_eq_true hev
    refine ⟨by unfold T bhTLP; rw [hc0]; simp, fun h => ?_⟩
    unfold W bhEdgeWeight
    cases h1 : ((inst.kind h).isH0Plus && inst.inc h w)
    · cases h2 : ((inst.kind h).isQEdge && inst.inc h w)
      · rfl
      · exfalso
        have hpos : 0 < inst.totalQ w := by
          unfold ChildAtomInstance.totalQ
          exact (countP_pos_iff _ _).mpr ⟨h, mem_finRange h, h2⟩
        omega
    · simp
  -- Rounding precondition 3: LP degree bound for every `w ∈ W_act` (`V_tight \ {v1}`)
  have hy_deg : ∀ w : Fin n', W_act w = true →
      sumFinQ M (fun h => Q.ofNat (W h w) * y h) ≤ Q.ofNat (T w) := by
    intro w hwW
    have hw_and := Bool.and_eq_true_iff.mp hwW
    have hw_tight := Bool.and_eq_true_iff.mp hw_and.1
    have hw_deg : inst.vertexDeg w = L := of_decide_eq_true hw_tight.1
    have hw_b0 : inst.b2FreeAt w < k - 2 := of_decide_eq_true hw_tight.2
    have hw_ne : w ≠ v1 := fun heq => by rw [heq] at hw_and; simp at hw_and
    -- Pure-`Nat` margin: `bhStdWeightSum inst w + 2 * defNum ≤ L * bhTLP inst w`
    have hnat_margin : bhStdWeightSum inst w + 2 * defNum ≤ L * T w := by
      cases bh_max3_cases (k * (L - A1)) (k * (L - A1) + k * C' - L) (k * bhCtot inst - L) with
      | inr hor =>
        cases hor with
        | inr hdef3 =>
          have h3 : defNum = k * bhCtot inst - L := hdef3
          have hite : (if L < k * bhCtot inst then k * bhCtot inst - L else 0) = k * bhCtot inst - L := by
            split
            · rfl
            · omega
          have hwok := hWok w hw_deg hw_b0 hw_ne
          rw [hite] at hwok
          change bhStdWeightSum inst w + 2 * defNum ≤ L * bhTLP inst w
          rw [h3]; exact hwok
        | inl hdef2 =>
          have h2 : defNum = k * (L - A1) + k * C' - L := hdef2
          have hTC_w := bh_tight_vertex_TC inst hn' hw_deg
          have hTC_1 := bh_tight_vertex_TC inst hn' hv1_deg
          unfold bh_bTot at hTC_w hTC_1
          have hzub := bh_stdWeightSum_ub_general inst hw_deg
          have htlp := bh_mul_TLP_identity inst hk3 hL4 w (by omega)
          have hglob := bh_global_balance_star0 inst
          have hsum2 := bh_sumFin_add_two_le (fun x => inst.bUsed x) hw_ne
          have hC'_eq : inst.totalQ v1 + C' = bhCtot inst :=
            (bh_color_Q_splits inst v1 (fun _ => ⟨0, by omega⟩)).1
          have hbal : 2 * inst.bUsed w + 2 * C' + A1 ≤ 2 * L - 2 * k + 4 := by
            unfold A1; omega
          have ⟨hcore1, hcore2⟩ := bh_G0_margin_core k L (inst.bUsed w) A1 C' hk hL_lo hL_hi halpha hbal
          have hbw_split : (2 * L - 6 * k) * inst.bUsed w + 6 * (k * inst.bUsed w) =
              2 * (L * inst.bUsed w) := by
            have hs : (2 * L - 6 * k) + 6 * k = 2 * L := by omega
            calc (2 * L - 6 * k) * inst.bUsed w + 6 * (k * inst.bUsed w)
                = (2 * L - 6 * k) * inst.bUsed w + (6 * k) * inst.bUsed w := by rw [Nat.mul_assoc]
              _ = ((2 * L - 6 * k) + 6 * k) * inst.bUsed w := (Nat.add_mul _ _ _).symm
              _ = (2 * L) * inst.bUsed w := by rw [hs]
              _ = 2 * (L * inst.bUsed w) := Nat.mul_assoc 2 L (inst.bUsed w)
          have hcw_le : L * inst.totalQ w ≤ 5 * (k * inst.totalQ w) := by
            have := Nat.mul_le_mul_right (inst.totalQ w) (by omega : L ≤ 5 * k)
            rwa [Nat.mul_assoc] at this
          have heta_le : L * (if 0 < inst.totalQ w then 1 else 0) ≤ L := by
            have h1 : (if 0 < inst.totalQ w then 1 else 0) ≤ 1 := by split <;> omega
            have h2' := Nat.mul_le_mul_left L h1
            rwa [Nat.mul_one] at h2'
          have hA1_split : 2 * (k * A1) + 2 * (k * (L - A1)) = 2 * (k * L) := by
            rw [← Nat.mul_add, ← Nat.mul_add]; congr 2; unfold A1; omega
          change bhStdWeightSum inst w + 2 * defNum ≤ L * bhTLP inst w
          rw [h2]
          omega
      | inl hdef1 =>
        have h1 : defNum = k * (L - A1) := hdef1
        have hTC_w := bh_tight_vertex_TC inst hn' hw_deg
        have hTC_1 := bh_tight_vertex_TC inst hn' hv1_deg
        unfold bh_bTot at hTC_w hTC_1
        have hzub := bh_stdWeightSum_ub_general inst hw_deg
        have htlp := bh_mul_TLP_identity inst hk3 hL4 w (by omega)
        have hglob := bh_global_balance_star0 inst
        have hsum2 := bh_sumFin_add_two_le (fun x => inst.bUsed x) hw_ne
        have hC'_eq : inst.totalQ v1 + C' = bhCtot inst :=
          (bh_color_Q_splits inst v1 (fun _ => ⟨0, by omega⟩)).1
        have hbal : 2 * inst.bUsed w + 2 * C' + A1 ≤ 2 * L - 2 * k + 4 := by
          unfold A1; omega
        have ⟨hcore1, _⟩ := bh_G0_margin_core k L (inst.bUsed w) A1 C' hk hL_lo hL_hi halpha hbal
        have hbw_split : (2 * L - 6 * k) * inst.bUsed w + 6 * (k * inst.bUsed w) =
            2 * (L * inst.bUsed w) := by
          have hs : (2 * L - 6 * k) + 6 * k = 2 * L := by omega
          calc (2 * L - 6 * k) * inst.bUsed w + 6 * (k * inst.bUsed w)
              = (2 * L - 6 * k) * inst.bUsed w + (6 * k) * inst.bUsed w := by rw [Nat.mul_assoc]
            _ = ((2 * L - 6 * k) + 6 * k) * inst.bUsed w := (Nat.add_mul _ _ _).symm
            _ = (2 * L) * inst.bUsed w := by rw [hs]
            _ = 2 * (L * inst.bUsed w) := Nat.mul_assoc 2 L (inst.bUsed w)
        have hcw_le : L * inst.totalQ w ≤ 5 * (k * inst.totalQ w) := by
          have := Nat.mul_le_mul_right (inst.totalQ w) (by omega : L ≤ 5 * k)
          rwa [Nat.mul_assoc] at this
        have heta_le : L * (if 0 < inst.totalQ w then 1 else 0) ≤ L := by
          have h1' : (if 0 < inst.totalQ w then 1 else 0) ≤ 1 := by split <;> omega
          have h2' := Nat.mul_le_mul_left L h1'
          rwa [Nat.mul_one] at h2'
        have hA1_split : 2 * (k * A1) + 2 * (k * (L - A1)) = 2 * (k * L) := by
          rw [← Nat.mul_add, ← Nat.mul_add]; congr 2; unfold A1; omega
        change bhStdWeightSum inst w + 2 * defNum ≤ L * bhTLP inst w
        rw [h1]
        omega
    -- Lift `hnat_margin` to `Q`: `∑ W(h, w) * y h ≤ T w`
    have hpt : ∀ h : Fin M, Q.ofNat (W h w) * y h ≤
        Q.ofNat (W h w) * z h + Q.ofNat 2 * (y h - y1 h) := by
      intro h
      have hy_sp : y h = y1 h + (y h - y1 h) := by
        rw [Q.add_comm, Q.sub_add_cancel]
      have hdiff_nn : (0 : Q) ≤ y h - y1 h := by
        have h1 := Q.add_le_add_right (hy1_le_y h) (-y1 h)
        rw [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at h1
        exact h1
      have hW_le2 : Q.ofNat (W h w) ≤ Q.ofNat 2 := Q.ofNat_le_ofNat.mpr (by
        unfold W bhEdgeWeight
        split
        · omega
        · split <;> omega)
      calc Q.ofNat (W h w) * y h
          = Q.ofNat (W h w) * (y1 h + (y h - y1 h)) := congrArg (Q.ofNat (W h w) * ·) hy_sp
        _ = Q.ofNat (W h w) * y1 h + Q.ofNat (W h w) * (y h - y1 h) := Q.left_distrib _ _ _
        _ ≤ Q.ofNat (W h w) * z h + Q.ofNat 2 * (y h - y1 h) :=
            Q.add_le_add
              (Q.mul_le_mul_of_nonneg_left (hy1_le_z h) (Q.ofNat_nonneg _))
              (Q.mul_le_mul_of_nonneg_right hW_le2 hdiff_nn)
    have hsum1 := sumFinQ_le hpt
    rw [sumFinQ_add, sumFinQ_const_mul] at hsum1
    have hz_sum : sumFinQ M (fun h => Q.ofNat (W h w) * z h) =
        Q.ofNat (bhStdWeightSum inst w) / Q.ofNat L := by
      unfold bhStdWeightSum W z
      rw [← sumFinQ_ofNat, Q.div_eq_mul_inv, ← bh_sumFinQ_mul_right]
      apply sumFinQ_congr; intro h
      rw [Q.div_eq_mul_inv, ← Q.mul_assoc, ← Q.ofNat_mul]
    rw [hz_sum] at hsum1
    have hsum2 := Q.add_le_add_left (Q.mul_le_mul_of_nonneg_left hy_def (Q.ofNat_nonneg 2))
      (Q.ofNat (bhStdWeightSum inst w) / Q.ofNat L)
    have hcomb : Q.ofNat (bhStdWeightSum inst w) / Q.ofNat L +
        Q.ofNat 2 * (Q.ofNat defNum / Q.ofNat L) =
        Q.ofNat (bhStdWeightSum inst w + 2 * defNum) / Q.ofNat L := by
      rw [Q.div_eq_mul_inv, Q.div_eq_mul_inv, ← Q.mul_assoc, ← Q.ofNat_mul,
          ← Q.right_distrib, ← Q.ofNat_add, ← Q.div_eq_mul_inv]
    rw [hcomb] at hsum2
    have hfin : Q.ofNat (bhStdWeightSum inst w + 2 * defNum) / Q.ofNat L ≤ Q.ofNat (T w) := by
      rw [Q.div_le_iff hLposQ, Q.mul_comm, ← Q.ofNat_mul]
      exact Q.ofNat_le_ofNat.mpr hnat_margin
    exact Q.le_trans hsum1 (Q.le_trans hsum2 hfin)
  -- Apply Weighted-KLS Iterative Rounding (Lemma 3.2) to `\widetilde{M}_{v_1}`!
  have ⟨F, hF_base, hF_deg⟩ :=
    weighted_kls_rounding Mat W W_act evenV T y hW_sum hW_even hy_base hy_deg
  -- Extract `k` vertex-deletion trimmed spanning trees + `k` single-edge attachments to `v1`
  have hloopless : ∀ h, (bh_isH0Plus inst h = true ∨ ∃ i, bh_isEi inst i h = true) →
      inst.inc h v1 = true → ∃ w, w ≠ v1 ∧ inst.inc h w = true := by
    intro h _ _
    have ⟨x, y0, hne, hx, hy0⟩ := (setCard_ge_two_iff (inst.inc h)).mp (bh_inc_card_ge_two inst h)
    cases decEq x v1 with
    | isTrue hxv => exact ⟨y0, fun hyv => hne (hxv.trans hyv.symm), hy0⟩
    | isFalse hxv => exact ⟨x, hxv, hx⟩
  have ⟨Tsub, fv, hTsub_val, _, hfv_val, hnd_i, hdisj_ij, hF_iff, hTrees_props⟩ :=
    vertexDeletion_base_to_trees hn' v1 (bh_isH0Plus inst) (bh_isEi inst) inst.inc
      hloopless hrank hF_base
  let Trees : Fin k → List (Fin M × Fin n' × Fin n') := fun i => ((fv i).1, v1, (fv i).2) :: Tsub i
  have hTrees_nd : ∀ i, NoDup ((Trees i).map Prod.fst) := fun i => by
    unfold Trees; rw [List.map_cons]; exact .cons (hnd_i i).1 (hnd_i i).2
  have hTrees_disj : ∀ i j, i ≠ j → ∀ e1 ∈ Trees i, ∀ e2 ∈ Trees j, e1.1 ≠ e2.1 := by
    intro i j hij e1 he1 e2 he2
    cases he1 with
    | head =>
      cases he2 with
      | head => exact (hdisj_ij i j hij).1
      | tail _ he2' =>
        intro heq
        exact (hdisj_ij i j hij).2.1 (List.mem_map.mpr ⟨e2, he2', heq.symm⟩)
    | tail _ he1' =>
      cases he2 with
      | head =>
        intro heq
        exact (hdisj_ij j i hij.symm).2.1 (List.mem_map.mpr ⟨e1, he1', heq⟩)
      | tail _ he2' => exact (hdisj_ij i j hij).2.2 e1 he1' e2 he2'
  let assign := bh_assignOfTrees Trees
  have hvalid : ∀ h i a b, assign h = some (i, a, b) →
      a ≠ b ∧ inst.inc h a = true ∧ inst.inc h b = true ∧
      (∀ j : Fin k, inst.kind h = .qEdge j → i = j) := by
    intro h i a b hass
    have hmem : (h, a, b) ∈ Trees i := (bh_assignOfTrees_eq_some_iff hTrees_nd hTrees_disj).mp hass
    cases hmem with
    | head =>
      have ⟨_, hkind, hincv1, hincw, hwne⟩ := hfv_val i
      refine ⟨hwne.symm, hincv1, hincw, fun j hkj => ?_⟩
      cases hkind with
      | inl hH => unfold bh_isH0Plus at hH; rw [hkj] at hH; cases hH
      | inr hE =>
        unfold bh_isEi at hE; rw [hkj, bh_atomEdgeKind_beq_qEdge_iff] at hE; dsimp only at hE
        exact (beq_iff_eq.mp hE).symm
    | tail _ hmem' =>
      have ⟨_, hkind, hinca, hincb, hab, _, _⟩ := hTsub_val i (h, a, b) hmem'
      refine ⟨hab, hinca, hincb, fun j hkj => ?_⟩
      cases hkind with
      | inl hH => unfold bh_isH0Plus at hH; rw [hkj] at hH; cases hH
      | inr hE =>
        have hEi := hE.1
        unfold bh_isEi at hEi; rw [hkj, bh_atomEdgeKind_beq_qEdge_iff] at hEi; dsimp only at hEi
        exact (beq_iff_eq.mp hEi).symm
  refine ⟨{
    assign := assign
    valid := hvalid
    connected := fun i => ⟨by omega, fun x y => by
      have hconn := (hTrees_props i).2.1 x y
      apply bh_trimReach_to_adjReach _ _ hconn
      intro e he
      have hass : assign e.1 = some (i, e.2.1, e.2.2) :=
        (bh_assignOfTrees_eq_some_iff hTrees_nd hTrees_disj).mpr he
      exact ⟨⟨e.1, Or.inl hass⟩, ⟨e.1, Or.inr hass⟩⟩⟩
    tight_bound := fun v hv_deg => by
      have husedQ_le : usedQ inst assign v ≤ inst.totalQ v := by
        unfold usedQ ChildAtomInstance.totalQ
        exact countP_le_of_imp _ _ (fun h hh => (Bool.and_eq_true_iff.mp hh).1) _
      cases decEq v v1 with
      | isTrue hvv1 =>
        -- **Case 1: `v = v1`!** Every trimmed H0^+ edge or used Q-edge at `v1` is one of the `k` edges `fv i`!
        rw [hvv1]
        have hsum_v1 : trimUsedH0 inst assign v1 + usedQ inst assign v1 ≤ k := by
          let pH : Fin M → Bool := fun h =>
            (inst.kind h).isH0Plus &&
            match assign h with
            | some (_, a, b) => (a == v1) || (b == v1)
            | none => false
          let pQ : Fin M → Bool := fun h =>
            (inst.kind h).isQEdge && inst.inc h v1 && (assign h).isSome
          have hpt_le : ∀ h : Fin M, b2n (pH h) + b2n (pQ h) ≤
              b2n ((List.finRange k).any (fun i => h == (fv i).1)) := by
            intro h
            cases hpH : pH h
            · cases hpQ : pQ h
              · exact Nat.zero_le _
              · have ⟨h1, hsome⟩ := Bool.and_eq_true_iff.mp hpQ
                have ⟨hQ, hv1_inc⟩ := Bool.and_eq_true_iff.mp h1
                cases hass : assign h with
                | none => rw [hass] at hsome; cases hsome
                | some p =>
                  rcases p with ⟨i, a, b⟩
                  have hmem : (h, a, b) ∈ Trees i :=
                    (bh_assignOfTrees_eq_some_iff hTrees_nd hTrees_disj).mp hass
                  cases hmem with
                  | head =>
                    have hany : (List.finRange k).any (fun j => (fv i).1 == (fv j).1) = true :=
                      List.any_eq_true.mpr ⟨i, mem_finRange i, beq_self_eq_true _⟩
                    rw [hany]; decide
                  | tail _ hmem' =>
                    exfalso
                    have hkind := (hTsub_val i (h, a, b) hmem').2.1
                    cases hkind with
                    | inl hH =>
                      unfold bh_isH0Plus at hH
                      cases hkd : inst.kind h with
                      | h0_3 | h0_2 | i0_3 => rw [hkd] at hQ; cases hQ
                      | qEdge _ => rw [hkd] at hH; cases hH
                    | inr hE => rw [hv1_inc] at hE; cases hE.2
            · have ⟨hH, hm⟩ := Bool.and_eq_true_iff.mp hpH
              have hpQ_f : pQ h = false := by
                unfold pQ
                have hQf : (inst.kind h).isQEdge = false := by
                  cases hkd : inst.kind h with
                  | h0_3 | h0_2 | i0_3 => rfl
                  | qEdge _ => rw [hkd] at hH; cases hH
                rw [hQf]; rfl
              rw [hpQ_f]
              cases hass : assign h with
              | none => rw [hass] at hm; cases hm
              | some p =>
                rcases p with ⟨i, a, b⟩
                rw [hass] at hm
                have hmem : (h, a, b) ∈ Trees i :=
                  (bh_assignOfTrees_eq_some_iff hTrees_nd hTrees_disj).mp hass
                cases hmem with
                | head =>
                  have hany : (List.finRange k).any (fun j => (fv i).1 == (fv j).1) = true :=
                    List.any_eq_true.mpr ⟨i, mem_finRange i, beq_self_eq_true _⟩
                  rw [hany]; decide
                | tail _ hmem' =>
                  exfalso
                  have ⟨_, _, _, _, _, hane, hbne⟩ := hTsub_val i (h, a, b) hmem'
                  cases Bool.or_eq_true_iff.mp hm with
                  | inl ha => exact hane (beq_iff_eq.mp ha)
                  | inr hb => exact hbne (beq_iff_eq.mp hb)
          have h1 : trimUsedH0 inst assign v1 + usedQ inst assign v1 ≤
              (List.finRange M).countP (fun h => (List.finRange k).any (fun i => h == (fv i).1)) := by
            change (List.finRange M).countP pH + (List.finRange M).countP pQ ≤ _
            rw [← bh_sumFin_b2n, ← bh_sumFin_b2n, ← bh_sumFin_b2n, ← sumFin_add]
            exact sumFin_le hpt_le
          have h2 : (List.finRange M).countP (fun h => (List.finRange k).any (fun i => h == (fv i).1)) ≤ k := by
            rw [← listSum_b2n]
            have hle := listSum_le (List.finRange M) (fun h _ =>
              b2n_any_le_listSum (fun i : Fin k => h == (fv i).1) (List.finRange k))
            rw [listSum_swap] at hle
            have hcongr : listSum (List.finRange k) (fun i => listSum (List.finRange M) (fun h => b2n (h == (fv i).1))) =
                listSum (List.finRange k) (fun _ => 1) :=
              listSum_congr _ (fun i _ => by rw [listSum_b2n, countP_finRange_beq])
            rw [hcongr, listSum_const, length_finRange, Nat.mul_one] at hle
            exact hle
          omega
        have hTC := bh_tight_vertex_TC inst hn' hv1_deg
        unfold bh_bTot at hTC
        have husedQ_v1 : usedQ inst assign v1 ≤ inst.totalQ v1 := hvv1 ▸ husedQ_le
        omega
      | isFalse hvne =>
        cases Nat.lt_or_ge (inst.b2FreeAt v) (k - 2) with
        | inr hb0_ge =>
          -- **Case 2: `v ≠ v1`, `k - 2 ≤ b2FreeAt v`!** Automatic from `vertexDeg_decomp`.
          have htrim_le : trimUsedH0 inst assign v ≤ bh_hv inst v := by
            unfold trimUsedH0 bh_hv bh_isH0Plus
            apply countP_le_of_imp; intro h hh
            have ⟨hH, hm⟩ := Bool.and_eq_true_iff.mp hh
            cases hass : assign h with
            | none => rw [hass] at hm; cases hm
            | some p =>
              rcases p with ⟨i, a, b⟩
              rw [hass] at hm
              have ⟨_, hinca, hincb, _⟩ := hvalid h i a b hass
              refine Bool.and_eq_true_iff.mpr ⟨hH, ?_⟩
              cases Bool.or_eq_true_iff.mp hm with
              | inl ha => rw [← beq_iff_eq.mp ha]; exact hinca
              | inr hb => rw [← beq_iff_eq.mp hb]; exact hincb
          have hvd := bh_vertexDeg_decomp inst v
          unfold bh_bTot at hvd
          omega
        | inl hb0_lt =>
          -- **Case 3: `v ≠ v1`, `b2FreeAt v < k - 2` (`W_act v = true`)!** From `weighted_kls_rounding`.
          have hvW : W_act v = true := by
            unfold W_act
            rw [decide_eq_true hv_deg, decide_eq_true hb0_lt, bne_eq_true_of_ne hvne]; rfl
          have hbd := hF_deg v hvW
          have hdeg_le : 2 * trimUsedH0 inst assign v + usedQ inst assign v ≤
              sumSet F (fun h => W h v) := by
            unfold trimUsedH0 usedQ sumSet
            rw [← bh_sumFin_b2n, ← bh_sumFin_b2n, bh_sumFin_eq_listSum, ← listSum_mul_left,
                ← bh_sumFin_eq_listSum, ← sumFin_add]
            apply sumFin_le; intro h
            cases hass : assign h with
            | none => simp [b2n]
            | some p =>
              rcases p with ⟨i, a, b⟩
              have hmem : (h, a, b) ∈ Trees i :=
                (bh_assignOfTrees_eq_some_iff hTrees_nd hTrees_disj).mp hass
              have hFh : F h = true := (hF_iff h).mpr ⟨i, by
                cases hmem with
                | head => exact Or.inl rfl
                | tail _ hmem' => exact Or.inr (List.mem_map.mpr ⟨(h, a, b), hmem', rfl⟩)⟩
              have ⟨_, hinca, hincb, _⟩ := hvalid h i a b hass
              rw [hFh]; dsimp only [Option.isSome]; simp only [↓reduceIte, Bool.and_true]
              unfold W bhEdgeWeight
              cases hkd : inst.kind h with
              | h0_3 | h0_2 | i0_3 =>
                dsimp only [AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge]
                cases hor : ((a == v) || (b == v))
                · simp [b2n]
                · have hincv : inst.inc h v = true := by
                    cases Bool.or_eq_true_iff.mp hor with
                    | inl ha => rw [← beq_iff_eq.mp ha]; exact hinca
                    | inr hb => rw [← beq_iff_eq.mp hb]; exact hincb
                  rw [hincv]; simp [b2n]
              | qEdge _ =>
                dsimp only [AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge]
                cases inst.inc h v <;> simp [b2n]
          have hTC_v := bh_tight_vertex_TC inst hn' hv_deg
          unfold bh_bTot at hTC_v
          change sumSet F (fun h => W h v) ≤
            bhTLP inst v + (if decide (inst.totalQ v = 0) then 4 else 5) at hbd
          unfold bhTLP at hbd
          cases Nat.eq_zero_or_pos (inst.totalQ v) with
          | inl hc0 =>
            rw [hc0] at hbd husedQ_le ⊢
            simp at hbd husedQ_le ⊢
            omega
          | inr hcpos =>
            have hne0 : decide (inst.totalQ v = 0) = false := by
              cases hd : decide (inst.totalQ v = 0)
              · rfl
              · have := of_decide_eq_true hd; omega
            rw [hne0] at hbd
            simp only [hcpos, ↓reduceIte, Bool.false_eq_true] at hbd
            omega
  }⟩

/-! ## 5. Lemma 5.1 Bridge (`smartDropColoop_of_childAtom`) — Definitionally Equal to `SmartDropColoopHyp` -/

/-- Direct instantiation of WS4's `SmartDropColoopHyp` from `Kriesell.ClaimCMatroids.smartDrop_coloop_structure`.
    Signature is 100% definitionally equal to `Kriesell.SmartDropColoopHyp`! -/
theorem smartDropColoop_of_childAtom
    {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (_hk : 3 ≤ k) (hn' : 3 ≤ n')
    (v1 : Fin n') (D : Fin M → Bool)
    (hvalid : ∀ h : Fin M, D h = true →
      (match inst.kind h with | .h0_3 => true | _ => false) = true ∧ inst.inc h v1 = true)
    (hrank : (loreaUnionMatroid (fun (i : Fin k) (h : Fin M) (v : Fin n') =>
      ((inst.kind h).isH0Plus || (inst.kind h == .qEdge i)) &&
      (if D h && (v == v1) then false else inst.inc h v))).rank setUniv = k * (n' - 1))
    (R : Fin M → Bool)
    (hR : ∀ e : Fin M, R e = true →
      (match inst.kind e with | .h0_3 => true | _ => false) = true ∧
      D e = false ∧ inst.inc e v1 = true ∧
      (loreaUnionMatroid (fun (i : Fin k) (h : Fin M) (v : Fin n') =>
        ((inst.kind h).isH0Plus || (inst.kind h == .qEdge i)) &&
        (if setInsert e D h && (v == v1) then false else inst.inc h v))).rank setUniv < k * (n' - 1)) :
    ∃ (Bmax : Fin M → Bool) (Qi : Fin k → Fin n' → Fin n'),
      let Q := meetPart Qi
      setSub R Bmax ∧
      (∀ h : Fin M, Bmax h = true ↔
        ((inst.kind h).isH0Plus = true ∧
          crossesPart (fun h v => if D h && (v == v1) then false else inst.inc h v) Q h = true) ∨
        ∃ i : Fin k, (inst.kind h == .qEdge i) = true ∧ crossesPart inst.inc (Qi i) h = true) ∧
      setCard Bmax = sumFin k (fun i => numParts (Qi i) - 1) ∧
      (numParts Q = 2 → setCard R ≤ k) ∧
      (numParts Q = 3 →
        (∃ e : Fin M, R e = true ∧
          ∃ x y : Fin n',
            (if D e && (x == v1) then false else inst.inc e x) = true ∧
            (if D e && (y == v1) then false else inst.inc e y) = true ∧
            Q v1 ≠ Q x ∧ Q v1 ≠ Q y ∧ Q x ≠ Q y) →
        setCard R ≤ k) := by
  let incD : Fin M → Fin n' → Bool := fun h v => if D h && (v == v1) then false else inst.inc h v
  have hR_sub : ∀ e : Fin M, R e = true →
      bh_isH0Plus inst e = true ∧ incD e v1 = true ∧ setCard (incD e) = 3 ∧
      (childAtomMatroid (bh_isH0Plus inst) (bh_isEi inst) (dropV1Inc v1 e incD)).rank setUniv < k * (n' - 1) := by
    intro e hRe
    have ⟨h3, hDf, hv1, hlt⟩ := hR e hRe
    have hH : bh_isH0Plus inst e = true := by
      unfold bh_isH0Plus
      cases hkd : inst.kind e with
      | h0_3 => rfl
      | h0_2 | i0_3 | qEdge _ => rw [hkd] at h3; cases h3
    have hinc_eq : incD e = inst.inc e := funext fun v => by dsimp only [incD]; rw [hDf]; rfl
    have hcard3 : setCard (incD e) = 3 := by
      rw [hinc_eq]
      have hc := inst.inc_card e
      cases hkd : inst.kind e with
      | h0_3 => rw [hkd] at hc; exact hc
      | h0_2 | i0_3 | qEdge _ => rw [hkd] at h3; cases h3
    have hdrop_eq : dropV1Inc v1 e incD =
        fun h v => if setInsert e D h && (v == v1) then false else inst.inc h v := by
      funext h v
      unfold dropV1Inc incD setInsert
      by_cases hhe : h = e
      · by_cases hvv : v = v1
        · simp [hhe, hvv]
        · simp [hhe, hvv, beq_eq_false_of_ne hvv]
      · simp [hhe, beq_eq_false_of_ne hhe]
    refine ⟨hH, by rw [hinc_eq]; exact hv1, hcard3, ?_⟩
    rw [hdrop_eq]
    exact hlt
  have ⟨Bmax, Qi, hR_sub_B, hB_iff, hB_card, _, hPart3, hPart4⟩ :=
    smartDrop_coloop_structure hn' v1 (bh_isH0Plus inst) (bh_isEi inst)
      (bh_disj_H inst) (bh_disj_E inst) incD hrank R hR_sub
  refine ⟨Bmax, Qi, hR_sub_B, ?_, hB_card, fun hq2 => Nat.le_trans (hPart3 hq2).1 (hPart3 hq2).2, hPart4⟩
  intro h
  rw [hB_iff h]
  constructor
  · intro hor
    cases hor with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      rcases h2 with ⟨i, hEi, hcr⟩
      have hDf : D h = false := by
        cases hDh : D h
        · rfl
        · exfalso
          have h3 := (hvalid h hDh).1
          unfold bh_isEi at hEi; rw [bh_atomEdgeKind_beq_qEdge_iff] at hEi
          cases hkd : inst.kind h with
          | h0_3 => rw [hkd] at hEi; cases hEi
          | h0_2 | i0_3 | qEdge _ => rw [hkd] at h3; cases h3
      have hinc_eq : incD h = inst.inc h := funext fun v => by dsimp only [incD]; rw [hDf]; rfl
      have hcr' : crossesPart inst.inc (Qi i) h = true := by
        unfold crossesPart at hcr ⊢; rw [← hinc_eq]; exact hcr
      exact Or.inr ⟨i, hEi, hcr'⟩
  · intro hor
    cases hor with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      rcases h2 with ⟨i, hEi, hcr⟩
      have hDf : D h = false := by
        cases hDh : D h
        · rfl
        · exfalso
          have h3 := (hvalid h hDh).1
          rw [bh_atomEdgeKind_beq_qEdge_iff] at hEi
          cases hkd : inst.kind h with
          | h0_3 => rw [hkd] at hEi; cases hEi
          | h0_2 | i0_3 | qEdge _ => rw [hkd] at h3; cases h3
      have hinc_eq : incD h = inst.inc h := funext fun v => by dsimp only [incD]; rw [hDf]; rfl
      have hcr' : crossesPart incD (Qi i) h = true := by
        unfold crossesPart at hcr ⊢; rw [hinc_eq]; exact hcr
      exact Or.inr ⟨i, hEi, hcr'⟩

end Kriesell
