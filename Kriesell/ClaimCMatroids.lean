/-
  Kriesell/ClaimCMatroids.lean (prototype: work/WS3_ClaimC_Matroids_Proto.lean)
  High-level matroid union interfaces for Claims B and C:
  1. Child-atom Lorea union wrappers (`cmChildAtomInc`, `childAtomMatroid`, full rank,
     polymatroid deficit + base extension, base-to-trees) — used by Claim B §4,
     Claim C Step 5.1, Claim C Step 5.3, and Lemma 5.1.
  2. Branch H Vertex-Deletion Matroid Union `M̃_{v₁}` (Step 5.2 of `simplified_proof_v1.md`):
     `r = 2 * k` Lorea matroids (`k` copies of `M_i^{⊖ v₁}` on `Fin (n - 1)` + `k` rank-1
     uniform matroids `U_i^{v₁}` via `Fin 2 ↪ Fin (n - 1)`), with exact full-rank iff,
     polymatroid deficit + base extension, and base-to-trees (`k` trimmed spanning trees
     on `Fin n` whose degree at `v1` is exactly 1).
  3. Lemma 5.1 Coloop / `B_max` Submodular Lattice Structure (`smartDrop_coloop_structure`)
     for Branch L (Step 5.3 of `simplified_proof_v1.md`), proving all 4 parts.

  Pure Lean 4.37.0 core (`import Kriesell.GenHyperPacking` only):
  ZERO Mathlib, ZERO external dependencies, ZERO `sorry`, ZERO custom axioms.
-/

import Kriesell.GenHyperPacking

namespace Kriesell

open KriesellPilot

/-! ## 1. Elementary Helpers on `numParts`, `crossesPart`, `sumFin`, and `setCard` -/

private theorem cm_fin_bne_iff {n : Nat} (a b : Fin n) : (a != b) = true ↔ a ≠ b := by
  unfold bne
  cases h : (a == b)
  · refine ⟨fun _ hab => ?_, fun _ => rfl⟩
    have ht : (a == b) = true := beq_iff_eq.mpr hab
    rw [ht] at h; cases h
  · refine ⟨fun hc => (by cases hc), fun hne => absurd (beq_iff_eq.mp h) hne⟩

private theorem cm_list_any_eq_true {α : Type u} (p : α → Bool) :
    ∀ l : List α, l.any p = true ↔ ∃ x, x ∈ l ∧ p x = true
  | [] => ⟨fun h => (by cases h), fun ⟨_, hx, _⟩ => (nomatch hx)⟩
  | a :: l => by
    have ih := cm_list_any_eq_true p l
    cases h : p a
    · have hstep : (a :: l).any p = l.any p := by simp [h]
      rw [hstep, ih]
      constructor
      · intro ⟨x, hx, hpx⟩; exact ⟨x, List.Mem.tail _ hx, hpx⟩
      · intro ⟨x, hx, hpx⟩
        cases hx with
        | head => rw [h] at hpx; cases hpx
        | tail _ hm => exact ⟨x, hm, hpx⟩
    · have hstep : (a :: l).any p = true := by simp [h]
      rw [hstep]
      exact ⟨fun _ => ⟨a, List.Mem.head _, h⟩, fun _ => rfl⟩

private theorem cm_crossesPart_iff {n m : Nat} (inc : Fin m → Fin n → Bool)
    (p : Fin n → Fin n) (h : Fin m) :
    crossesPart inc p h = true ↔
      ∃ u v : Fin n, inc h u = true ∧ inc h v = true ∧ p u ≠ p v := by
  unfold crossesPart
  rw [cm_list_any_eq_true]
  constructor
  · intro ⟨u, _, hu_and⟩
    have ⟨hu, hv_any⟩ := Bool.and_eq_true_iff.mp hu_and
    have ⟨v, _, hv_and⟩ := (cm_list_any_eq_true _ _).mp hv_any
    have ⟨hv, hne⟩ := Bool.and_eq_true_iff.mp hv_and
    exact ⟨u, v, hu, hv, (cm_fin_bne_iff _ _).mp hne⟩
  · intro ⟨u, v, hu, hv, hne⟩
    refine ⟨u, mem_finRange u, Bool.and_eq_true_iff.mpr ⟨hu, ?_⟩⟩
    exact (cm_list_any_eq_true _ _).mpr ⟨v, mem_finRange v,
      Bool.and_eq_true_iff.mpr ⟨hv, (cm_fin_bne_iff _ _).mpr hne⟩⟩

private theorem cm_numParts_pos {n : Nat} (hn : 0 < n) (p : Fin n → Fin n) :
    1 ≤ numParts p := by
  unfold numParts
  let c0 := p ⟨0, hn⟩
  have hmem : c0 ∈ List.finRange n := mem_finRange c0
  have hpred : (List.finRange n).any (fun x => p x == c0) = true :=
    (cm_list_any_eq_true _ _).mpr ⟨⟨0, hn⟩, mem_finRange _, beq_iff_eq.mpr rfl⟩
  have hpos : 0 < (List.finRange n).countP (fun c => (List.finRange n).any (fun x => p x == c)) :=
    (countP_pos_iff _ _).mpr ⟨c0, hmem, hpred⟩
  omega

private theorem cm_numParts_le {n : Nat} (p : Fin n → Fin n) : numParts p ≤ n := by
  unfold numParts
  have hle := countP_le_length (fun c => (List.finRange n).any (fun x => p x == c)) (List.finRange n)
  rw [length_finRange] at hle
  exact hle

private theorem cm_sumFin_const (k c : Nat) : sumFin k (fun _ => c) = k * c := by
  have hrec : ∀ (l : List (Fin k)), l.foldr (fun _ acc => c + acc) 0 = l.length * c := by
    intro l
    induction l with
    | nil => simp
    | cons _ ls ih =>
      change c + ls.foldr (fun _ acc => c + acc) 0 = (ls.length + 1) * c
      rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  unfold sumFin
  rw [hrec, length_finRange]

private theorem cm_sumFin_sub_complement {n k : Nat} (hn : 0 < n) (P : Fin k → Fin n → Fin n) :
    sumFin k (fun i => n - numParts (P i)) + sumFin k (fun i => numParts (P i) - 1) =
    k * (n - 1) := by
  rw [← sumFin_add, ← cm_sumFin_const k (n - 1)]
  apply sumFin_congr
  intro i
  have h1 := cm_numParts_pos hn (P i)
  have h2 := cm_numParts_le (P i)
  omega

private theorem cm_sumFin_countP_disj {m k : Nat}
    (E : Fin k → Fin m → Bool)
    (hdisj : ∀ i j, i ≠ j → ∀ h, E i h = true → E j h = false) :
    (List.finRange m).countP (fun h => (List.finRange k).any (fun i => E i h)) =
    sumFin k (fun i => (List.finRange m).countP (E i)) := by
  have hrec : ∀ (l : List (Fin m)),
      l.countP (fun h => (List.finRange k).any (fun i => E i h)) =
      sumFin k (fun i => l.countP (E i)) := by
    intro l
    induction l with
    | nil => simp [sumFin_zero]
    | cons a ls ih =>
      rw [countP_cons_b2n]
      have hstep : sumFin k (fun i => (a :: ls).countP (E i)) =
          sumFin k (fun i => b2n (E i a)) + sumFin k (fun i => ls.countP (E i)) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro i; exact countP_cons_b2n (E i) a ls
      rw [hstep, ← ih]
      have hpt : b2n ((List.finRange k).any (fun i => E i a)) = sumFin k (fun i => b2n (E i a)) := by
        cases hany : (List.finRange k).any (fun i => E i a)
        · have hall : ∀ i : Fin k, E i a = false := by
            intro i
            cases hi : E i a
            · rfl
            · have ht := (cm_list_any_eq_true (fun i => E i a) (List.finRange k)).mpr ⟨i, mem_finRange i, hi⟩
              rw [ht] at hany; cases hany
          have h0 : sumFin k (fun i => b2n (E i a)) = sumFin k (fun _ => 0) :=
            sumFin_congr (fun i => by rw [hall i]; rfl)
          rw [h0, sumFin_zero]; rfl
        · have ⟨i0, _, hi0⟩ := (cm_list_any_eq_true _ _).mp hany
          have h1 : ∀ (cs : List (Fin k)), NoDup cs → i0 ∈ cs →
              cs.foldr (fun i acc => b2n (E i a) + acc) 0 = 1 := by
            intro cs
            induction cs with
            | nil => intro _ h; exact (nomatch h)
            | cons c cs ihc =>
              intro hnd hmem
              cases hnd with
              | cons hnot hnd' =>
                simp only [List.foldr_cons]
                cases hmem with
                | head =>
                  have hz : ∀ (l' : List (Fin k)), (∀ j ∈ l', j ≠ i0) →
                      l'.foldr (fun i acc => b2n (E i a) + acc) 0 = 0 := by
                    intro l'
                    induction l' with
                    | nil => intro _; rfl
                    | cons b bs ihb =>
                      intro hne
                      have hbi : b ≠ i0 := hne b (List.Mem.head _)
                      have hEb : E b a = false := hdisj i0 b hbi.symm a hi0
                      change b2n (E b a) + bs.foldr (fun i acc => b2n (E i a) + acc) 0 = 0
                      rw [hEb, ihb (fun j hj => hne j (List.Mem.tail _ hj))]; rfl
                  rw [hi0, hz cs (fun j hj heq => hnot (heq ▸ hj))]; rfl
                | tail _ htail =>
                  have hci : c ≠ i0 := fun heq => hnot (heq ▸ htail)
                  have hEc : E c a = false := hdisj i0 c hci.symm a hi0
                  rw [hEc, ihc hnd' htail]; rfl
          unfold sumFin
          rw [h1 (List.finRange k) (noDup_finRange k) (mem_finRange i0)]; rfl
      omega
  exact hrec (List.finRange m)

private theorem cm_sumSubsetQ_disj_any {m k : Nat} (z : Fin m → Q)
    (E : Fin k → Fin m → Bool)
    (hdisj : ∀ i j, i ≠ j → ∀ h, E i h = true → E j h = false) :
    sumSubsetQ z (fun h => (List.finRange k).any (fun i => E i h)) =
    sumFinQ k (fun i => sumSubsetQ z (E i)) := by
  have hrec : ∀ (l : List (Fin m)),
      l.foldr (fun h acc => (if (List.finRange k).any (fun i => E i h) then z h else 0) + acc) 0 =
      sumFinQ k (fun i => l.foldr (fun h acc => (if E i h then z h else 0) + acc) 0) := by
    intro l
    induction l with
    | nil =>
      change (0 : Q) = sumFinQ k (fun _ => 0)
      exact (sumFinQ_zero k).symm
    | cons a ls ih =>
      simp only [List.foldr_cons]
      have hstep :
          sumFinQ k (fun i => (if E i a then z a else 0) +
            ls.foldr (fun h acc => (if E i h then z h else 0) + acc) 0) =
          sumFinQ k (fun i => if E i a then z a else 0) +
          sumFinQ k (fun i => ls.foldr (fun h acc => (if E i h then z h else 0) + acc) 0) :=
        sumFinQ_add _ _
      rw [hstep, ← ih]
      apply congrArg (· + _)
      cases hany : (List.finRange k).any (fun i => E i a)
      · have hall : ∀ i : Fin k, E i a = false := by
          intro i
          cases hi : E i a
          · rfl
          · have ht := (cm_list_any_eq_true (fun i => E i a) (List.finRange k)).mpr ⟨i, mem_finRange i, hi⟩
            rw [ht] at hany; cases hany
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Eq.trans (sumFinQ_congr (fun i => by simp [hall i])) (sumFinQ_zero k)).symm
      · simp only [↓reduceIte]
        have ⟨i0, _, hi0⟩ := (cm_list_any_eq_true _ _).mp hany
        have h1 : ∀ (cs : List (Fin k)), NoDup cs → i0 ∈ cs →
            cs.foldr (fun i acc => (if E i a then z a else 0) + acc) 0 = z a := by
          intro cs
          induction cs with
          | nil => intro _ h; exact (nomatch h)
          | cons c cs ihc =>
            intro hnd hmem
            cases hnd with
            | cons hnot hnd' =>
              simp only [List.foldr_cons]
              cases hmem with
              | head =>
                have hz : ∀ (l' : List (Fin k)), (∀ j ∈ l', j ≠ i0) →
                    l'.foldr (fun i acc => (if E i a then z a else 0) + acc) 0 = 0 := by
                  intro l'
                  induction l' with
                  | nil => intro _; rfl
                  | cons b bs ihb =>
                    intro hne
                    have hbi : b ≠ i0 := hne b (List.Mem.head _)
                    have hEb : E b a = false := hdisj i0 b hbi.symm a hi0
                    simp only [List.foldr_cons, hEb, Bool.false_eq_true, ↓reduceIte]
                    rw [Q.zero_add]
                    exact ihb (fun j hj => hne j (List.Mem.tail _ hj))
                rw [hi0, hz cs (fun j hj heq => hnot (heq ▸ hj))]
                simp only [↓reduceIte, Q.add_zero]
              | tail _ htail =>
                have hci : c ≠ i0 := fun heq => hnot (heq ▸ htail)
                have hEc : E c a = false := hdisj i0 c hci.symm a hi0
                simp only [hEc, Bool.false_eq_true, ↓reduceIte]
                rw [Q.zero_add]
                exact ihc hnd' htail
        unfold sumFinQ
        exact (h1 (List.finRange k) (noDup_finRange k) (mem_finRange i0)).symm
  exact hrec (List.finRange m)

private theorem cm_countP_any_le_sumFin {m k : Nat} (f : Fin k → Fin m → Bool) :
    (List.finRange m).countP (fun h => (List.finRange k).any (fun i => f i h)) ≤
    sumFin k (fun i => (List.finRange m).countP (f i)) := by
  have hrec : ∀ (l : List (Fin m)),
      l.countP (fun h => (List.finRange k).any (fun i => f i h)) ≤
      sumFin k (fun i => l.countP (f i)) := by
    intro l
    induction l with
    | nil => simp [sumFin_zero]
    | cons a ls ih =>
      rw [countP_cons_b2n]
      have hstep : sumFin k (fun i => (a :: ls).countP (f i)) =
          sumFin k (fun i => b2n (f i a)) + sumFin k (fun i => ls.countP (f i)) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro i; exact countP_cons_b2n (f i) a ls
      rw [hstep]
      have hpt : b2n ((List.finRange k).any (fun i => f i a)) ≤ sumFin k (fun i => b2n (f i a)) := by
        cases hany : (List.finRange k).any (fun i => f i a)
        · simp [b2n]
        · have ⟨i0, _, hi0⟩ := (cm_list_any_eq_true _ _).mp hany
          have hge1 : ∀ (cs : List (Fin k)), i0 ∈ cs →
              1 ≤ cs.foldr (fun i acc => b2n (f i a) + acc) 0 := by
            intro cs
            induction cs with
            | nil => intro h; exact (nomatch h)
            | cons c cs ihc =>
              intro hmem
              simp only [List.foldr_cons]
              cases hmem with
              | head => rw [hi0]; simp [b2n]
              | tail _ htail => have := ihc htail; omega
          change 1 ≤ sumFin k (fun i => b2n (f i a))
          exact hge1 (List.finRange k) (mem_finRange i0)
      omega
  exact hrec (List.finRange m)

private theorem cm_sumFin_split2 {k : Nat} (f : Fin (2 * k) → Nat) :
    sumFin (2 * k) f =
      sumFin k (fun i => f ⟨i.val, by have := i.isLt; omega⟩) +
      sumFin k (fun i => f ⟨k + i.val, by have := i.isLt; omega⟩) := by
  have hcast : ∀ (n1 n2 : Nat) (heq : n1 = n2) (g1 : Fin n1 → Nat) (g2 : Fin n2 → Nat),
      (∀ i : Fin n1, g1 i = g2 ⟨i.val, heq ▸ i.isLt⟩) → sumFin n1 g1 = sumFin n2 g2 := by
    intro n1 n2 heq; subst heq; intro g1 g2 h; exact sumFin_congr h
  have hrec : ∀ (a b : Nat) (g : Fin (a + b) → Nat),
      sumFin (a + b) g =
        sumFin a (fun i => g ⟨i.val, by have := i.isLt; omega⟩) +
        sumFin b (fun j => g ⟨a + j.val, by have := j.isLt; omega⟩) := by
    intro a
    induction a with
    | zero =>
      intro b g
      have h0 : sumFin 0 (fun i => g ⟨i.val, by have := i.isLt; omega⟩) = 0 := rfl
      have h1 : sumFin (0 + b) g = sumFin b (fun j => g ⟨0 + j.val, by have := j.isLt; omega⟩) :=
        hcast (0 + b) b (Nat.zero_add b) g
          (fun j => g ⟨0 + j.val, by have := j.isLt; omega⟩)
          (fun i => congrArg g (Fin.ext (by dsimp only; omega)))
      rw [h0, h1]
      exact (Nat.zero_add _).symm
    | succ a ih =>
      intro b g
      have hsucc : (a + 1) + b = (a + b) + 1 := by omega
      have hfr : ∀ (n : Nat) (h : Fin (n + 1) → Nat),
          sumFin (n + 1) h = h ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => h (Fin.succ i)) := by
        intro n h
        unfold sumFin
        rw [List.finRange_succ, List.foldr_cons]
        have hmap : ∀ (l : List (Fin n)),
            (l.map Fin.succ).foldr (fun i acc => h i + acc) 0 =
            l.foldr (fun i acc => h (Fin.succ i) + acc) 0 := by
          intro l
          induction l with
          | nil => rfl
          | cons x xs ihx => simp only [List.map_cons, List.foldr_cons, ihx]
        rw [hmap]; rfl
      have hrew : sumFin ((a + 1) + b) g =
          g ⟨0, by omega⟩ + sumFin (a + b) (fun i => g ⟨i.val + 1, by have := i.isLt; omega⟩) := by
        rw [hcast ((a + 1) + b) ((a + b) + 1) hsucc g (fun i => g ⟨i.val, by have := i.isLt; omega⟩)
              (fun _ => rfl), hfr]
        apply congrArg (g ⟨0, by omega⟩ + ·)
        apply sumFin_congr; intro i; rfl
      rw [hrew, ih b (fun i => g ⟨i.val + 1, by have := i.isLt; omega⟩), hfr a]
      have h1 : sumFin a (fun i => g ⟨i.val + 1, by have := i.isLt; omega⟩) =
          sumFin a (fun i => g ⟨(Fin.succ i).val, by have := i.isLt; omega⟩) :=
        sumFin_congr (fun _ => rfl)
      have h2 : sumFin b (fun j => g ⟨a + j.val + 1, by have := j.isLt; omega⟩) =
          sumFin b (fun j => g ⟨(a + 1) + j.val, by have := j.isLt; omega⟩) :=
        sumFin_congr (fun j => congrArg g (Fin.ext (by dsimp only; omega)))
      rw [h1, h2]; dsimp only; omega
  have h2k : 2 * k = k + k := by omega
  rw [hcast (2 * k) (k + k) h2k f (fun i => f ⟨i.val, by have := i.isLt; omega⟩) (fun _ => rfl)]
  exact hrec k k (fun i => f ⟨i.val, by have := i.isLt; omega⟩)

private theorem cm_ite_disj_add (z : Q) (a b : Bool) (h : a = true → b = false) :
    (if (a || b) then z else 0) = (if a then z else 0) + (if b then z else 0) := by
  cases a with
  | false => simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Q.zero_add]
  | true =>
    have hb := h rfl; subst hb
    simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte, Q.add_zero]

/-! ## 2. Child Atom Lorea Union Interface (Claims B & C) -/

def cmChildAtomInc {n m k : Nat} (H0plus : Fin m → Bool)
    (E_col : Fin k → Fin m → Bool) (inc : Fin m → Fin n → Bool) :
    Fin k → Fin m → Fin n → Bool :=
  fun i h v => (H0plus h || E_col i h) && inc h v

def childAtomMatroid {n m k : Nat} (H0plus : Fin m → Bool)
    (E_col : Fin k → Fin m → Bool) (inc : Fin m → Fin n → Bool) : Matroid m :=
  loreaUnionMatroid (cmChildAtomInc H0plus E_col inc)

private theorem childAtom_crossesPart_eq {n m k : Nat} (H0plus : Fin m → Bool)
    (E_col : Fin k → Fin m → Bool) (inc : Fin m → Fin n → Bool)
    (i : Fin k) (p : Fin n → Fin n) (h : Fin m) :
    crossesPart (cmChildAtomInc H0plus E_col inc i) p h =
      ((H0plus h || E_col i h) && crossesPart inc p h) := by
  cases hact : (H0plus h || E_col i h)
  · cases hc : crossesPart (cmChildAtomInc H0plus E_col inc i) p h
    · simp
    · exfalso
      have ⟨u, _, hu, _, _⟩ := (cm_crossesPart_iff _ _ _).mp hc
      unfold cmChildAtomInc at hu; rw [hact] at hu; cases hu
  · simp only [Bool.true_and]
    cases h1 : crossesPart (cmChildAtomInc H0plus E_col inc i) p h <;> cases h2 : crossesPart inc p h
    · rfl
    · exfalso
      have ⟨u, v, hu, hv, hne⟩ := (cm_crossesPart_iff _ _ _).mp h2
      have ht := (cm_crossesPart_iff (cmChildAtomInc H0plus E_col inc i) p h).mpr
        ⟨u, v, by unfold cmChildAtomInc; rw [hact, hu]; rfl,
               by unfold cmChildAtomInc; rw [hact, hv]; rfl, hne⟩
      rw [ht] at h1; cases h1
    · exfalso
      have ⟨u, v, hu, hv, hne⟩ := (cm_crossesPart_iff _ _ _).mp h1
      unfold cmChildAtomInc at hu hv; rw [hact, Bool.true_and] at hu hv
      have ht := (cm_crossesPart_iff inc p h).mpr ⟨u, v, hu, hv, hne⟩
      rw [ht] at h2; cases h2
    · rfl

private theorem childAtom_crossesAny_eq {n m k : Nat} (H0plus : Fin m → Bool)
    (E_col : Fin k → Fin m → Bool)
    (inc : Fin m → Fin n → Bool) (P : Fin k → Fin n → Fin n) (h : Fin m) :
    crossesAny (cmChildAtomInc H0plus E_col inc) P h =
      ((H0plus h && crossesPart inc (meetPart P) h) ||
       (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h)) := by
  have hiff : crossesAny (cmChildAtomInc H0plus E_col inc) P h = true ↔
      ((H0plus h && crossesPart inc (meetPart P) h) ||
       (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h)) = true := by
    unfold crossesAny
    rw [cm_list_any_eq_true, Bool.or_eq_true_iff, Bool.and_eq_true_iff, cm_list_any_eq_true]
    constructor
    · intro ⟨i, _, hi⟩
      rw [childAtom_crossesPart_eq] at hi
      have ⟨hor, hcr⟩ := Bool.and_eq_true_iff.mp hi
      cases Bool.or_eq_true_iff.mp hor with
      | inl hH => exact Or.inl ⟨hH, (crossesPart_meetPart_iff inc P h).mpr ⟨i, hcr⟩⟩
      | inr hE => exact Or.inr ⟨i, mem_finRange i, Bool.and_eq_true_iff.mpr ⟨hE, hcr⟩⟩
    · intro hor
      cases hor with
      | inl h1 =>
        have ⟨hH, hm⟩ := h1
        have ⟨i, hi⟩ := (crossesPart_meetPart_iff inc P h).mp hm
        refine ⟨i, mem_finRange i, ?_⟩
        rw [childAtom_crossesPart_eq, hH]; simp [hi]
      | inr h2 =>
        have ⟨i, _, hEcr⟩ := h2
        have ⟨hE, hcr⟩ := Bool.and_eq_true_iff.mp hEcr
        refine ⟨i, mem_finRange i, ?_⟩
        rw [childAtom_crossesPart_eq, hE, Bool.or_true]; simp [hcr]
  cases h1 : crossesAny (cmChildAtomInc H0plus E_col inc) P h <;>
  cases h2 : ((H0plus h && crossesPart inc (meetPart P) h) ||
              (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h))
  · rfl
  · exfalso; have := hiff.mpr h2; rw [this] at h1; cases h1
  · exfalso; have := hiff.mp h1; rw [this] at h2; cases h2
  · rfl

private theorem childAtom_eCross_eq {n m k : Nat} (H0plus : Fin m → Bool)
    (E_col : Fin k → Fin m → Bool)
    (hdisj_H : ∀ i h, H0plus h = true → E_col i h = false)
    (hdisj_E : ∀ i j, i ≠ j → ∀ h, E_col i h = true → E_col j h = false)
    (inc : Fin m → Fin n → Bool) (P : Fin k → Fin n → Fin n) :
    eCross (cmChildAtomInc H0plus E_col inc) setUniv P =
      eCross1 inc H0plus (meetPart P) +
      sumFin k (fun i => eCross1 inc (E_col i) (P i)) := by
  unfold eCross eCross1
  have h1 : (List.finRange m).countP
      (fun h => setUniv h && crossesAny (cmChildAtomInc H0plus E_col inc) P h) =
      (List.finRange m).countP (fun h =>
        (H0plus h && crossesPart inc (meetPart P) h) ||
        (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h)) := by
    apply countP_congr; intro h _
    unfold setUniv; rw [Bool.true_and, childAtom_crossesAny_eq H0plus E_col inc P h]
  rw [h1]
  have hsplit := countP_add_diff
    (fun h => (H0plus h && crossesPart inc (meetPart P) h) ||
              (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h))
    H0plus (List.finRange m)
  rw [hsplit]
  have hpart1 :
      (List.finRange m).countP (fun h =>
        ((H0plus h && crossesPart inc (meetPart P) h) ||
         (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h)) && H0plus h) =
      (List.finRange m).countP (fun h => H0plus h && crossesPart inc (meetPart P) h) := by
    apply countP_congr; intro h _
    cases hH : H0plus h
    · simp
    · have hany : (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h) = false := by
        cases h0 : (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h)
        · rfl
        · have ⟨i, _, hi⟩ := (cm_list_any_eq_true _ _).mp h0
          rw [hdisj_H i h hH] at hi; cases hi
      simp [hany]
  have hpart2 :
      (List.finRange m).countP (fun h =>
        ((H0plus h && crossesPart inc (meetPart P) h) ||
         (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h)) && !H0plus h) =
      (List.finRange m).countP (fun h =>
        (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h)) := by
    apply countP_congr; intro h _
    cases hH : H0plus h
    · simp
    · have hany : (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h) = false := by
        cases h0 : (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h)
        · rfl
        · have ⟨i, _, hi⟩ := (cm_list_any_eq_true _ _).mp h0
          rw [hdisj_H i h hH] at hi; cases hi
      simp [hany]
  rw [hpart1, hpart2]
  rw [cm_sumFin_countP_disj (fun i h => E_col i h && crossesPart inc (P i) h)
    (fun i j hne h hi => by
      have hEi := (Bool.and_eq_true_iff.mp hi).1
      rw [hdisj_E i j hne h hEi]; rfl)]

theorem childAtom_fullRank_iff {n m k : Nat} (hn : 0 < n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool)
    (hdisj_H : ∀ i h, H0plus h = true → E_col i h = false)
    (hdisj_E : ∀ i j, i ≠ j → ∀ h, E_col i h = true → E_col j h = false)
    (inc : Fin m → Fin n → Bool) :
    (childAtomMatroid H0plus E_col inc).rank setUniv = k * (n - 1) ↔
      ∀ P : Fin k → Fin n → Fin n,
        sumFin k (fun i => numParts (P i) - 1) ≤
          eCross1 inc H0plus (meetPart P) +
          sumFin k (fun i => eCross1 inc (E_col i) (P i)) := by
  unfold childAtomMatroid
  have hle_max : (loreaUnionMatroid (cmChildAtomInc H0plus E_col inc)).rank setUniv ≤ k * (n - 1) := by
    let p0 : Fin k → Fin n → Fin n := fun _ _ => ⟨0, hn⟩
    have hdu := loreaUnion_rank_le_dual (cmChildAtomInc H0plus E_col inc) setUniv p0
    have hnp : ∀ i : Fin k, numParts (p0 i) = 1 := by
      intro i; unfold numParts p0
      have hcongr : (List.finRange n).countP
          (fun c => (List.finRange n).any (fun _ : Fin n => (⟨0, hn⟩ : Fin n) == c)) =
          (List.finRange n).countP (fun c => c == ⟨0, hn⟩) := by
        apply countP_congr; intro c _
        cases hc : (c == ⟨0, hn⟩)
        · cases hany : (List.finRange n).any (fun _ : Fin n => (⟨0, hn⟩ : Fin n) == c)
          · rfl
          · have ⟨_, _, h0c⟩ := (cm_list_any_eq_true _ _).mp hany
            have := beq_iff_eq.mp h0c; rw [← this, beq_self_eq_true] at hc; cases hc
        · exact (cm_list_any_eq_true _ _).mpr
            ⟨⟨0, hn⟩, mem_finRange _, beq_iff_eq.mpr (beq_iff_eq.mp hc).symm⟩
      rw [hcongr, countP_finRange_beq]
    have hcr0 : eCross (cmChildAtomInc H0plus E_col inc) setUniv p0 = 0 := by
      unfold eCross crossesAny
      apply countP_eq_zero_of_false; intro h
      cases hany : (List.finRange k).any (fun i => crossesPart (cmChildAtomInc H0plus E_col inc i) (p0 i) h)
      · simp
      · exfalso
        have ⟨i, _, hi⟩ := (cm_list_any_eq_true _ _).mp hany
        have ⟨_, _, _, _, hne⟩ := (cm_crossesPart_iff _ _ _).mp hi
        exact hne rfl
    have hsum : sumFin k (fun i => n - numParts (p0 i)) = k * (n - 1) := by
      rw [← cm_sumFin_const k (n - 1)]
      exact sumFin_congr (fun i => by rw [hnp i])
    rw [hsum, hcr0] at hdu; omega
  constructor
  · intro hrk P
    have hdu := loreaUnion_rank_le_dual (cmChildAtomInc H0plus E_col inc) setUniv P
    rw [childAtom_eCross_eq H0plus E_col hdisj_H hdisj_E inc P, hrk] at hdu
    have hcomp := cm_sumFin_sub_complement hn P
    omega
  · intro hall
    have ⟨P, _, _, heq⟩ := loreaUnion_rank_eq_min_partitions (cmChildAtomInc H0plus E_col inc) setUniv
    rw [childAtom_eCross_eq H0plus E_col hdisj_H hdisj_E inc P] at heq
    have hcomp := cm_sumFin_sub_complement hn P
    have hP := hall P
    omega

theorem childAtom_polymatroid_extend {n m k : Nat} (hn : 0 < n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool)
    (hdisj_H : ∀ i h, H0plus h = true → E_col i h = false)
    (hdisj_E : ∀ i j, i ≠ j → ∀ h, E_col i h = true → E_col j h = false)
    (inc : Fin m → Fin n → Bool)
    (hrank : (childAtomMatroid H0plus E_col inc).rank setUniv = k * (n - 1))
    (z : Fin m → Q) (hz0 : ∀ h, (0 : Q) ≤ z h) (hz1 : ∀ h, z h ≤ (1 : Q))
    (defBound : Q)
    (hdef : ∀ P : Fin k → Fin n → Fin n,
      Q.ofNat (sumFin k (fun i => numParts (P i) - 1)) -
        sumSubsetQ z (fun h => H0plus h && crossesPart inc (meetPart P) h) -
        sumFinQ k (fun i => sumSubsetQ z (fun h => E_col i h && crossesPart inc (P i) h))
        ≤ defBound) :
    ∃ y1 y : Fin m → Q,
      InIndepPolytope (childAtomMatroid H0plus E_col inc) y1 ∧
      InBasePolytope (childAtomMatroid H0plus E_col inc) y ∧
      (∀ h, y1 h ≤ z h) ∧
      (∀ h, y1 h ≤ y h) ∧
      sumFinQ m (fun h => y h - y1 h) ≤ defBound := by
  have ⟨y1, P, hy1, hy1z, _, _, hlb⟩ :=
    loreaUnion_polymatroid_bound (cmChildAtomInc H0plus E_col inc) z hz0 hz1
  have ⟨y, hy, h1y, hdiff⟩ := polymatroid_base_extend (childAtomMatroid H0plus E_col inc) hy1
  have hsum_z :
      sumSubsetQ z (crossesAny (cmChildAtomInc H0plus E_col inc) P) =
      sumSubsetQ z (fun h => H0plus h && crossesPart inc (meetPart P) h) +
      sumFinQ k (fun i => sumSubsetQ z (fun h => E_col i h && crossesPart inc (P i) h)) := by
    rw [← cm_sumSubsetQ_disj_any z (fun i h => E_col i h && crossesPart inc (P i) h)
          (fun i j hne h hi => by rw [hdisj_E i j hne h (Bool.and_eq_true_iff.mp hi).1]; rfl)]
    unfold sumSubsetQ
    rw [← sumFinQ_add]
    apply sumFinQ_congr
    intro h
    rw [childAtom_crossesAny_eq H0plus E_col inc P h]
    apply cm_ite_disj_add
    intro hHc
    have hH := (Bool.and_eq_true_iff.mp hHc).1
    cases h0 : (List.finRange k).any (fun i => E_col i h && crossesPart inc (P i) h)
    · rfl
    · have ⟨i, _, hi⟩ := (cm_list_any_eq_true _ _).mp h0
      rw [hdisj_H i h hH] at hi; cases hi
  rw [hsum_z] at hlb
  have hcomp := cm_sumFin_sub_complement hn P
  have htot_eq : Q.ofNat ((childAtomMatroid H0plus E_col inc).rank setUniv) =
      Q.ofNat (sumFin k (fun i => n - numParts (P i))) +
      Q.ofNat (sumFin k (fun i => numParts (P i) - 1)) := by
    rw [hrank, ← hcomp, Q.ofNat_add]
  refine ⟨y1, y, hy1, hy, hy1z, h1y, ?_⟩
  rw [hdiff, htot_eq]
  have hbound :
      Q.ofNat (sumFin k (fun i => n - numParts (P i))) +
        Q.ofNat (sumFin k (fun i => numParts (P i) - 1)) - sumFinQ m y1 ≤
      Q.ofNat (sumFin k (fun i => numParts (P i) - 1)) -
        sumSubsetQ z (fun h => H0plus h && crossesPart inc (meetPart P) h) -
        sumFinQ k (fun i => sumSubsetQ z (fun h => E_col i h && crossesPart inc (P i) h)) := by
    let A := Q.ofNat (sumFin k (fun i => n - numParts (P i)))
    let B := Q.ofNat (sumFin k (fun i => numParts (P i) - 1))
    let C := sumSubsetQ z (fun h => H0plus h && crossesPart inc (meetPart P) h)
    let D := sumFinQ k (fun i => sumSubsetQ z (fun h => E_col i h && crossesPart inc (P i) h))
    have hneg := Q.neg_le_neg hlb
    have hadd := Q.add_le_add_left hneg (A + B)
    have hrew1 : (A + B) + (-sumFinQ m y1) = A + B - sumFinQ m y1 :=
      (Q.sub_eq_add_neg (A + B) (sumFinQ m y1)).symm
    have hrew2 : (A + B) + -(A + (C + D)) = B - C - D := by
      have hzero : (A + (C + D)) + (B - C - D) = A + B := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        rw [Q.add_assoc A (C + D), ← Q.add_assoc (C + D), Q.add_comm (C + D) (B + -C),
            Q.add_assoc B (-C), ← Q.add_assoc (-C) C D, Q.neg_add_cancel, Q.zero_add,
            Q.add_assoc B D (-D), Q.add_neg_cancel, Q.add_zero]
      have h1 := congrArg (· + -(A + (C + D))) hzero
      rw [Q.add_comm (A + (C + D)) (B - C - D), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h1
      exact h1.symm
    change A + B - sumFinQ m y1 ≤ B - C - D
    rw [← hrew1, ← hrew2]
    exact hadd
  exact Q.le_trans hbound (hdef P)

theorem childAtom_base_to_trees {n m k : Nat} (hn : 0 < n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool)
    (inc : Fin m → Fin n → Bool)
    (hrank : (childAtomMatroid H0plus E_col inc).rank setUniv = k * (n - 1))
    {F : Fin m → Bool} (hF : (childAtomMatroid H0plus E_col inc).IsBase F) :
    ∃ T : Fin k → List (Fin m × Fin n × Fin n),
      (∀ i, ∀ e ∈ T i,
        F e.1 = true ∧ (H0plus e.1 = true ∨ E_col i e.1 = true) ∧
        inc e.1 e.2.1 = true ∧ inc e.1 e.2.2 = true ∧ e.2.1 ≠ e.2.2) ∧
      (∀ i, NoDup ((T i).map Prod.fst)) ∧
      (∀ i j, i ≠ j → ∀ e1 ∈ T i, ∀ e2 ∈ T j, e1.1 ≠ e2.1) ∧
      (∀ h, F h = true ↔ ∃ i, h ∈ (T i).map Prod.fst) ∧
      (∀ i, (T i).length = n - 1 ∧ TrimConnected (T i) ∧ TrimAcyclic (T i)) := by
  have hrk' : (loreaUnionMatroid (cmChildAtomInc H0plus E_col inc)).rank setUniv =
      sumFin k (fun _ => n - 1) := by rw [cm_sumFin_const]; exact hrank
  have ⟨T, hval, hnd, hdisj, hpart, htrees⟩ :=
    loreaUnion_base_to_trees (cmChildAtomInc H0plus E_col inc) (fun _ => n)
      (fun _ => hn) (fun _ => Nat.le_refl n) (fun _ _ v hv => absurd v.isLt (by omega))
      hrk' hF
  refine ⟨T, ?_, hnd, hdisj, hpart, fun i => ?_⟩
  · intro i e he
    have ⟨hFe, hinc1, hinc2, hne, _, _⟩ := hval i e he
    unfold cmChildAtomInc at hinc1 hinc2
    have ⟨hor, hu⟩ := Bool.and_eq_true_iff.mp hinc1
    have ⟨_, hv⟩ := Bool.and_eq_true_iff.mp hinc2
    exact ⟨hFe, Bool.or_eq_true_iff.mp hor, hu, hv, hne⟩
  · have ⟨hlen, hconn, hacyc⟩ := htrees i
    exact ⟨hlen, fun x y => hconn x y x.isLt y.isLt, hacyc⟩

/-! ## 3. Branch H Vertex-Deletion Matroid Union `M̃_{v₁}` (Step 5.2 of `simplified_proof_v1.md`) -/

/-- Order-preserving embedding `Fin (n - 1) ↪ Fin n` skipping vertex `v1`. -/
def skipVert {n : Nat} (v1 : Fin n) (w : Fin (n - 1)) : Fin n :=
  if h : w.val < v1.val then ⟨w.val, Nat.lt_trans h v1.isLt⟩
  else ⟨w.val + 1, by have := w.isLt; have := v1.isLt; omega⟩

theorem skipVert_ne {n : Nat} (v1 : Fin n) (w : Fin (n - 1)) : skipVert v1 w ≠ v1 := by
  unfold skipVert
  split
  · next h => intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  · next h => intro heq; have := congrArg Fin.val heq; dsimp only at this; omega

theorem skipVert_inj {n : Nat} (v1 : Fin n) {w1 w2 : Fin (n - 1)}
    (h : skipVert v1 w1 = skipVert v1 w2) : w1 = w2 := by
  have hv := congrArg Fin.val h
  unfold skipVert at hv
  split at hv <;> split at hv <;> exact Fin.ext (by dsimp only at hv; omega)

theorem skipVert_surj {n : Nat} (v1 : Fin n) {x : Fin n} (hx : x ≠ v1) :
    ∃ w : Fin (n - 1), skipVert v1 w = x := by
  have hne : x.val ≠ v1.val := fun h => hx (Fin.ext h)
  cases Nat.lt_or_ge x.val v1.val with
  | inl hlt =>
    refine ⟨⟨x.val, by have := v1.isLt; omega⟩, ?_⟩
    unfold skipVert
    split
    · exact Fin.ext rfl
    · next hge => dsimp only at hge; omega
  | inr hge =>
    refine ⟨⟨x.val - 1, by have := x.isLt; have := v1.isLt; omega⟩, ?_⟩
    unfold skipVert
    split
    · next hlt => dsimp only at hlt; omega
    · exact Fin.ext (by dsimp only; omega)

/-- Restriction of hyperedge incidences to `S'' = Fin n \ {v1} ≅ Fin (n - 1)`. -/
def incDropV1 {n m : Nat} (v1 : Fin n) (inc : Fin m → Fin n → Bool) :
    Fin m → Fin (n - 1) → Bool :=
  fun h w => inc h (skipVert v1 w)

/-- `2k`-component Lorea union encoding `M̃_{v₁} = (⋁ M_i^{⊖ v₁}) ∨ (⋁ U_i^{v₁})`. -/
def vertexDeletionInc {n m k : Nat} (_hn : 3 ≤ n) (v1 : Fin n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool)
    (inc : Fin m → Fin n → Bool) :
    Fin (2 * k) → Fin m → Fin (n - 1) → Bool :=
  fun c h w =>
    if hc : c.val < k then
      let i : Fin k := ⟨c.val, hc⟩
      (H0plus h || (E_col i h && !inc h v1)) && inc h (skipVert v1 w)
    else
      let i : Fin k := ⟨c.val - k, by have := c.isLt; omega⟩
      decide (w.val < 2) && (H0plus h || E_col i h) && inc h v1

def vertexDeletionMatroid {n m k : Nat} (hn : 3 ≤ n) (v1 : Fin n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool)
    (inc : Fin m → Fin n → Bool) : Matroid m :=
  loreaUnionMatroid (vertexDeletionInc hn v1 H0plus E_col inc)

/-- Exact active-edge indicator `E_act(P, S0)` from Step 5.2.1 of `simplified_proof_v1.md`. -/
def vertexDelActive {n m k : Nat} (v1 : Fin n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool)
    (inc : Fin m → Fin n → Bool)
    (P : Fin k → Fin (n - 1) → Fin (n - 1)) (S0 : Fin k → Bool) (h : Fin m) : Bool :=
  (H0plus h && (crossesPart (incDropV1 v1 inc) (meetPart P) h ||
    ((List.finRange k).any S0 && inc h v1))) ||
  (List.finRange k).any (fun i =>
    E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)))

private theorem numParts_fin2_part {N : Nat} (hN : 2 ≤ N) (p : Fin N → Fin N)
    (hle : ∀ u : Fin N, (p u).val ≤ u.val)
    (hfix : ∀ w : Fin N, 2 ≤ w.val → p w = w) :
    N - numParts p = if (p ⟨0, by omega⟩ != p ⟨1, by omega⟩) then 0 else 1 := by
  let f0 : Fin N := ⟨0, by omega⟩
  let f1 : Fin N := ⟨1, by omega⟩
  have hp0 : p f0 = f0 := Fin.ext (by have := hle f0; dsimp only [f0] at this ⊢; omega)
  have hp1_le : (p f1).val ≤ 1 := hle f1
  change N - numParts p = if (p f0 != p f1) then 0 else 1
  cases hne : (p f0 != p f1)
  · have hp1 : p f1 = f0 := by
      cases decEq (p f0) (p f1) with
      | isTrue heq => exact heq.symm.trans hp0
      | isFalse hneq => rw [(cm_fin_bne_iff _ _).mpr hneq] at hne; cases hne
    have hnp : numParts p = N - 1 := by
      unfold numParts
      have hcongr : (List.finRange N).countP (fun c => (List.finRange N).any (fun x => p x == c)) =
          (List.finRange N).countP (fun c => c != f1) := by
        apply countP_congr; intro c _
        cases Nat.lt_or_ge c.val 2 with
        | inl hlt =>
          cases hcv : c.val with
          | zero =>
            have hc0 : c = f0 := Fin.ext hcv
            rw [hc0]
            have h1 : (f0 != f1) = true :=
              (cm_fin_bne_iff _ _).mpr (fun h => by have := congrArg Fin.val h; dsimp only [f0, f1] at this; omega)
            rw [h1]
            exact (cm_list_any_eq_true (fun x => p x == f0) (List.finRange N)).mpr ⟨f0, mem_finRange f0, beq_iff_eq.mpr hp0⟩
          | succ _ =>
            have hc1 : c = f1 := Fin.ext (by dsimp only [f1]; omega)
            rw [hc1]
            have h1 : (f1 != f1) = false := by simp
            rw [h1]
            cases hany : (List.finRange N).any (fun x => p x == f1)
            · rfl
            · exfalso
              have ⟨x, _, hx⟩ := (cm_list_any_eq_true _ _).mp hany
              have hpx := beq_iff_eq.mp hx
              cases Nat.lt_or_ge x.val 2 with
              | inl hx2 =>
                cases hxv : x.val with
                | zero =>
                  have hx0 : x = f0 := Fin.ext hxv
                  rw [hx0, hp0] at hpx; have := congrArg Fin.val hpx; dsimp only [f0, f1] at this; omega
                | succ _ =>
                  have hx1 : x = f1 := Fin.ext (by dsimp only [f1]; omega)
                  rw [hx1, hp1] at hpx; have := congrArg Fin.val hpx; dsimp only [f0, f1] at this; omega
              | inr hxge =>
                rw [hfix x hxge] at hpx; have := congrArg Fin.val hpx; dsimp only [f1] at this; omega
        | inr hge =>
          have h1 : (c != f1) = true :=
            (cm_fin_bne_iff _ _).mpr (fun h => by have := congrArg Fin.val h; dsimp only [f1] at this; omega)
          rw [h1]
          exact (cm_list_any_eq_true (fun x => p x == c) (List.finRange N)).mpr ⟨c, mem_finRange c, beq_iff_eq.mpr (hfix c hge)⟩
      rw [hcongr, countP_finRange_ne]
    rw [hnp]; simp; omega
  · have hp1 : p f1 = f1 := by
      have hneq := (cm_fin_bne_iff _ _).mp hne
      rw [hp0] at hneq
      have hf0v : f0.val = 0 := rfl
      have hf1v : f1.val = 1 := rfl
      have hv : (p f1).val ≠ 0 := fun h0 => hneq (Fin.ext (by rw [hf0v, h0]))
      exact Fin.ext (by rw [hf1v]; omega)
    have hid : ∀ x : Fin N, p x = x := by
      intro x
      cases Nat.lt_or_ge x.val 2 with
      | inl hx2 =>
        cases hxv : x.val with
        | zero => have hx0 : x = f0 := Fin.ext hxv; rw [hx0]; exact hp0
        | succ _ => have hx1 : x = f1 := Fin.ext (by dsimp only [f1]; omega); rw [hx1]; exact hp1
      | inr hxge => exact hfix x hxge
    have hnp : numParts p = N := by
      unfold numParts
      rw [countP_eq_length_of_true (fun c => (List.finRange N).any (fun x => p x == c))
        (fun c => (cm_list_any_eq_true (fun x => p x == c) (List.finRange N)).mpr
          ⟨c, mem_finRange c, beq_iff_eq.mpr (hid c)⟩), length_finRange]
    rw [hnp]; simp

private theorem vertexDel_crosses_upper {n m k : Nat} (hn : 3 ≤ n) (v1 : Fin n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool) (inc : Fin m → Fin n → Bool)
    (i : Fin k) (p : Fin (n - 1) → Fin (n - 1)) (h : Fin m) :
    crossesPart (vertexDeletionInc hn v1 H0plus E_col inc ⟨k + i.val, by have := i.isLt; omega⟩) p h =
      ((p ⟨0, by omega⟩ != p ⟨1, by omega⟩) && (H0plus h || E_col i h) && inc h v1) := by
  let f0 : Fin (n - 1) := ⟨0, by omega⟩
  let f1 : Fin (n - 1) := ⟨1, by omega⟩
  have hiff :
      crossesPart (vertexDeletionInc hn v1 H0plus E_col inc ⟨k + i.val, by have := i.isLt; omega⟩) p h = true ↔
      ((p f0 != p f1) && (H0plus h || E_col i h) && inc h v1) = true := by
    rw [cm_crossesPart_iff]
    constructor
    · intro ⟨u, v, hu, hv, hne⟩
      unfold vertexDeletionInc at hu hv
      have hnot : ¬ (k + i.val < k) := by omega
      simp only [hnot, ↓reduceDIte] at hu hv
      have ⟨hu1, hincv1⟩ := Bool.and_eq_true_iff.mp hu
      have ⟨hu2, hor⟩ := Bool.and_eq_true_iff.mp hu1
      have ⟨hv1, _⟩ := Bool.and_eq_true_iff.mp hv
      have ⟨hv2, _⟩ := Bool.and_eq_true_iff.mp hv1
      have hult : u.val < 2 := of_decide_eq_true hu2
      have hvlt : v.val < 2 := of_decide_eq_true hv2
      have h01 : p f0 ≠ p f1 := by
        intro heq
        apply hne
        have hpu : p u = p f0 := by
          cases huv : u.val with
          | zero => exact congrArg p (Fin.ext huv)
          | succ _ => exact (congrArg p (Fin.ext (by dsimp only [f1]; omega) : u = f1)).trans heq.symm
        have hpv : p v = p f0 := by
          cases hvv : v.val with
          | zero => exact congrArg p (Fin.ext hvv)
          | succ _ => exact (congrArg p (Fin.ext (by dsimp only [f1]; omega) : v = f1)).trans heq.symm
        exact hpu.trans hpv.symm
      have hi_eq : (⟨k + i.val - k, by have := i.isLt; omega⟩ : Fin k) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hi_eq] at hor
      simp [(cm_fin_bne_iff _ _).mpr h01, hor, hincv1]
    · intro hr
      have ⟨hr1, hincv1⟩ := Bool.and_eq_true_iff.mp hr
      have ⟨h01b, hor⟩ := Bool.and_eq_true_iff.mp hr1
      have h01 := (cm_fin_bne_iff _ _).mp h01b
      refine ⟨f0, f1, ?_, ?_, h01⟩
      · unfold vertexDeletionInc
        have hnot : ¬ (k + i.val < k) := by omega
        simp [f0, hnot, hor, hincv1]
      · unfold vertexDeletionInc
        have hnot : ¬ (k + i.val < k) := by omega
        simp [f1, hnot, hor, hincv1]
  cases h1 : crossesPart (vertexDeletionInc hn v1 H0plus E_col inc ⟨k + i.val, by have := i.isLt; omega⟩) p h <;>
  cases h2 : ((p f0 != p f1) && (H0plus h || E_col i h) && inc h v1)
  · rfl
  · exfalso; have := hiff.mpr h2; rw [this] at h1; cases h1
  · exfalso; have := hiff.mp h1; rw [this] at h2; cases h2
  · rfl

private theorem vertexDel_crosses_lower {n m k : Nat} (hn : 3 ≤ n) (v1 : Fin n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool) (inc : Fin m → Fin n → Bool)
    (i : Fin k) (p : Fin (n - 1) → Fin (n - 1)) (h : Fin m) :
    crossesPart (vertexDeletionInc hn v1 H0plus E_col inc ⟨i.val, by have := i.isLt; omega⟩) p h =
      ((H0plus h || (E_col i h && !inc h v1)) && crossesPart (incDropV1 v1 inc) p h) := by
  have hlt : i.val < k := i.isLt
  let f : Fin m → Fin (n - 1) → Bool :=
    fun h' w => (H0plus h' || (E_col i h' && !inc h' v1)) && incDropV1 v1 inc h' w
  have heq_inc : vertexDeletionInc hn v1 H0plus E_col inc ⟨i.val, by omega⟩ = f := by
    funext h' w; dsimp only [f]; unfold vertexDeletionInc incDropV1; simp [hlt]
  rw [heq_inc]
  cases hact : (H0plus h || (E_col i h && !inc h v1))
  · cases hc : crossesPart f p h
    · simp
    · exfalso; have ⟨u, v, hu, hv, hne⟩ := (cm_crossesPart_iff f p h).mp hc
      dsimp only [f] at hu; rw [hact] at hu; cases hu
  · simp only [Bool.true_and]
    cases h1 : crossesPart f p h <;>
    cases h2 : crossesPart (incDropV1 v1 inc) p h
    · rfl
    · exfalso
      have ⟨u, v, hu, hv, hne⟩ := (cm_crossesPart_iff (incDropV1 v1 inc) p h).mp h2
      have ht := (cm_crossesPart_iff f p h).mpr
        ⟨u, v, by dsimp only [f]; rw [hact, hu]; rfl, by dsimp only [f]; rw [hact, hv]; rfl, hne⟩
      rw [ht] at h1; cases h1
    · exfalso
      have ⟨u, v, hu, hv, hne⟩ := (cm_crossesPart_iff f p h).mp h1
      dsimp only [f] at hu hv; rw [hact, Bool.true_and] at hu hv
      have ht := (cm_crossesPart_iff (incDropV1 v1 inc) p h).mpr ⟨u, v, hu, hv, hne⟩
      rw [ht] at h2; cases h2
    · rfl

private theorem vertexDel_crossesAny_eq {n m k : Nat} (hn : 3 ≤ n) (v1 : Fin n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool) (inc : Fin m → Fin n → Bool)
    (p : Fin (2 * k) → Fin (n - 1) → Fin (n - 1)) (h : Fin m) :
    let P : Fin k → Fin (n - 1) → Fin (n - 1) := fun i => p ⟨i.val, by have := i.isLt; omega⟩
    let S0 : Fin k → Bool := fun i =>
      p ⟨k + i.val, by have := i.isLt; omega⟩ ⟨0, by omega⟩ !=
      p ⟨k + i.val, by have := i.isLt; omega⟩ ⟨1, by omega⟩
    crossesAny (vertexDeletionInc hn v1 H0plus E_col inc) p h =
      vertexDelActive v1 H0plus E_col inc P S0 h := by
  intro P S0
  have hiff : crossesAny (vertexDeletionInc hn v1 H0plus E_col inc) p h = true ↔
      vertexDelActive v1 H0plus E_col inc P S0 h = true := by
    unfold crossesAny vertexDelActive
    rw [cm_list_any_eq_true, Bool.or_eq_true_iff, Bool.and_eq_true_iff, Bool.or_eq_true_iff,
        Bool.and_eq_true_iff, cm_list_any_eq_true, cm_list_any_eq_true]
    constructor
    · intro ⟨c, _, hc⟩
      cases Nat.lt_or_ge c.val k with
      | inl hlt =>
        let i : Fin k := ⟨c.val, hlt⟩
        have hceq : c = ⟨i.val, by have := i.isLt; omega⟩ := Fin.ext rfl
        rw [hceq, vertexDel_crosses_lower] at hc
        have ⟨hor, hcr⟩ := Bool.and_eq_true_iff.mp hc
        cases Bool.or_eq_true_iff.mp hor with
        | inl hH =>
          exact Or.inl ⟨hH, Or.inl ((crossesPart_meetPart_iff (incDropV1 v1 inc) P h).mpr ⟨i, hcr⟩)⟩
        | inr hEn =>
          have ⟨hE, hnv1⟩ := Bool.and_eq_true_iff.mp hEn
          refine Or.inr ⟨i, mem_finRange i, Bool.and_eq_true_iff.mpr ⟨hE, ?_⟩⟩
          dsimp only [P]; simp [hnv1, hcr]
      | inr hge =>
        let i : Fin k := ⟨c.val - k, by have := c.isLt; omega⟩
        have hceq : c = ⟨k + i.val, by have := i.isLt; omega⟩ := Fin.ext (by dsimp only [i]; omega)
        rw [hceq, vertexDel_crosses_upper] at hc
        have ⟨hc1, hincv1⟩ := Bool.and_eq_true_iff.mp hc
        have ⟨hs0i, hor⟩ := Bool.and_eq_true_iff.mp hc1
        cases Bool.or_eq_true_iff.mp hor with
        | inl hH => exact Or.inl ⟨hH, Or.inr ⟨⟨i, mem_finRange i, hs0i⟩, hincv1⟩⟩
        | inr hE =>
          refine Or.inr ⟨i, mem_finRange i, Bool.and_eq_true_iff.mpr ⟨hE, ?_⟩⟩
          dsimp only [S0]; simp [hincv1, hs0i]
    · intro hor
      cases hor with
      | inl h1 =>
        have ⟨hH, hsub⟩ := h1
        cases hsub with
        | inl hmp =>
          have ⟨i, hi⟩ := (crossesPart_meetPart_iff (incDropV1 v1 inc) P h).mp hmp
          refine ⟨⟨i.val, by have := i.isLt; omega⟩, mem_finRange _, ?_⟩
          dsimp only [P] at hi
          rw [vertexDel_crosses_lower, hH]; simp [hi]
        | inr h2 =>
          have ⟨⟨i, _, hs0i⟩, hincv1⟩ := h2
          refine ⟨⟨k + i.val, by have := i.isLt; omega⟩, mem_finRange _, ?_⟩
          dsimp only [S0] at hs0i
          rw [vertexDel_crosses_upper]; simp [hs0i, hH, hincv1]
      | inr h2 =>
        have ⟨i, _, hE⟩ := h2
        have ⟨hEi, hsub⟩ := Bool.and_eq_true_iff.mp hE
        cases Bool.or_eq_true_iff.mp hsub with
        | inl ha =>
          have ⟨hincv1, hs0i⟩ := Bool.and_eq_true_iff.mp ha
          refine ⟨⟨k + i.val, by have := i.isLt; omega⟩, mem_finRange _, ?_⟩
          dsimp only [S0] at hs0i
          rw [vertexDel_crosses_upper]; simp [hs0i, hEi, hincv1]
        | inr hb =>
          have ⟨hnv1, hcr⟩ := Bool.and_eq_true_iff.mp hb
          refine ⟨⟨i.val, by have := i.isLt; omega⟩, mem_finRange _, ?_⟩
          dsimp only [P] at hcr
          rw [vertexDel_crosses_lower]; simp [hEi, hnv1, hcr]
  cases h1 : crossesAny (vertexDeletionInc hn v1 H0plus E_col inc) p h <;>
  cases h2 : vertexDelActive v1 H0plus E_col inc P S0 h
  · rfl
  · exfalso; have := hiff.mpr h2; rw [this] at h1; cases h1
  · exfalso; have := hiff.mp h1; rw [this] at h2; cases h2
  · rfl

theorem vertexDelActive_card_eq {n m k : Nat} (v1 : Fin n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool)
    (hdisj_H : ∀ i h, H0plus h = true → E_col i h = false)
    (hdisj_E : ∀ i j, i ≠ j → ∀ h, E_col i h = true → E_col j h = false)
    (inc : Fin m → Fin n → Bool)
    (P : Fin k → Fin (n - 1) → Fin (n - 1)) (S0 : Fin k → Bool) :
    setCard (vertexDelActive v1 H0plus E_col inc P S0) =
      setCard (fun h => H0plus h && (crossesPart (incDropV1 v1 inc) (meetPart P) h ||
        ((List.finRange k).any S0 && inc h v1))) +
      sumFin k (fun i =>
        setCard (fun h => E_col i h && inc h v1 && S0 i) +
        setCard (fun h => E_col i h && !inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)) := by
  unfold setCard vertexDelActive
  rw [countP_add_diff _ H0plus (List.finRange m)]
  have hpart1 :
      (List.finRange m).countP (fun h =>
        ((H0plus h && (crossesPart (incDropV1 v1 inc) (meetPart P) h ||
          ((List.finRange k).any S0 && inc h v1))) ||
         (List.finRange k).any (fun i =>
           E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)))) &&
        H0plus h) =
      (List.finRange m).countP (fun h => H0plus h && (crossesPart (incDropV1 v1 inc) (meetPart P) h ||
        ((List.finRange k).any S0 && inc h v1))) := by
    apply countP_congr; intro h _
    cases hH : H0plus h
    · simp
    · have hany : (List.finRange k).any (fun i =>
          E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h))) = false := by
        cases h0 : (List.finRange k).any _
        · rfl
        · have ⟨i, _, hi⟩ := (cm_list_any_eq_true _ _).mp h0
          rw [hdisj_H i h hH] at hi; cases hi
      simp [hany]
  have hpart2 :
      (List.finRange m).countP (fun h =>
        ((H0plus h && (crossesPart (incDropV1 v1 inc) (meetPart P) h ||
          ((List.finRange k).any S0 && inc h v1))) ||
         (List.finRange k).any (fun i =>
           E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)))) &&
        !H0plus h) =
      (List.finRange m).countP (fun h => (List.finRange k).any (fun i =>
        E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)))) := by
    apply countP_congr; intro h _
    cases hH : H0plus h
    · simp
    · have hany : (List.finRange k).any (fun i =>
          E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h))) = false := by
        cases h0 : (List.finRange k).any _
        · rfl
        · have ⟨i, _, hi⟩ := (cm_list_any_eq_true _ _).mp h0
          rw [hdisj_H i h hH] at hi; cases hi
      simp [hany]
  rw [hpart1, hpart2]
  have htail :
      (List.finRange m).countP (fun h => (List.finRange k).any (fun i =>
        E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)))) =
      sumFin k (fun i =>
        (List.finRange m).countP (fun h => E_col i h && inc h v1 && S0 i) +
        (List.finRange m).countP (fun h => E_col i h && !inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)) := by
    rw [cm_sumFin_countP_disj
      (fun i h => E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)))
      (fun i j hne h hi => by rw [hdisj_E i j hne h (Bool.and_eq_true_iff.mp hi).1]; rfl)]
    apply sumFin_congr; intro i
    rw [countP_add_diff _ (fun h => inc h v1) (List.finRange m)]
    have ha :
        (List.finRange m).countP (fun h =>
          (E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h))) && inc h v1) =
        (List.finRange m).countP (fun h => E_col i h && inc h v1 && S0 i) := by
      apply countP_congr; intro h _
      cases E_col i h <;> cases inc h v1 <;> cases S0 i <;>
        cases crossesPart (incDropV1 v1 inc) (P i) h <;> rfl
    have hb :
        (List.finRange m).countP (fun h =>
          (E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h))) && !inc h v1) =
        (List.finRange m).countP (fun h => E_col i h && !inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h) := by
      apply countP_congr; intro h _
      cases E_col i h <;> cases inc h v1 <;> cases S0 i <;>
        cases crossesPart (incDropV1 v1 inc) (P i) h <;> rfl
    rw [ha, hb]
  rw [htail]

theorem vertexDelActive_sumSubsetQ_eq {n m k : Nat} (v1 : Fin n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool)
    (hdisj_H : ∀ i h, H0plus h = true → E_col i h = false)
    (hdisj_E : ∀ i j, i ≠ j → ∀ h, E_col i h = true → E_col j h = false)
    (inc : Fin m → Fin n → Bool) (z : Fin m → Q)
    (P : Fin k → Fin (n - 1) → Fin (n - 1)) (S0 : Fin k → Bool) :
    sumSubsetQ z (vertexDelActive v1 H0plus E_col inc P S0) =
      sumSubsetQ z (fun h => H0plus h && (crossesPart (incDropV1 v1 inc) (meetPart P) h ||
        ((List.finRange k).any S0 && inc h v1))) +
      sumFinQ k (fun i =>
        sumSubsetQ z (fun h => E_col i h && inc h v1 && S0 i) +
        sumSubsetQ z (fun h => E_col i h && !inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)) := by
  have hE_split :
      sumFinQ k (fun i =>
        sumSubsetQ z (fun h => E_col i h && inc h v1 && S0 i) +
        sumSubsetQ z (fun h => E_col i h && !inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)) =
      sumSubsetQ z (fun h => (List.finRange k).any (fun i =>
        E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)))) := by
    rw [cm_sumSubsetQ_disj_any z
      (fun i h => E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)))
      (fun i j hne h hi => by rw [hdisj_E i j hne h (Bool.and_eq_true_iff.mp hi).1]; rfl)]
    apply sumFinQ_congr; intro i
    unfold sumSubsetQ; rw [← sumFinQ_add]
    apply sumFinQ_congr; intro h
    dsimp only
    have hbool :
        (E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h))) =
        ((E_col i h && inc h v1 && S0 i) ||
         (E_col i h && !inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)) := by
      cases E_col i h <;> cases inc h v1 <;> cases S0 i <;>
        cases crossesPart (incDropV1 v1 inc) (P i) h <;> rfl
    simp only [hbool]
    exact (cm_ite_disj_add (z h) _ _ (fun ha => by
      have hv1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).2
      rw [hv1]; simp)).symm
  rw [hE_split]
  unfold sumSubsetQ; rw [← sumFinQ_add]
  apply sumFinQ_congr; intro h
  unfold vertexDelActive
  apply cm_ite_disj_add
  intro hHc
  have hH := (Bool.and_eq_true_iff.mp hHc).1
  cases h0 : (List.finRange k).any (fun i =>
      E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P i) h)))
  · rfl
  · have ⟨i, _, hi⟩ := (cm_list_any_eq_true _ _).mp h0
    rw [hdisj_H i h hH] at hi; cases hi

private def mkVertexDelPart {n k : Nat} (hn : 3 ≤ n)
    (P : Fin k → Fin (n - 1) → Fin (n - 1)) (S0 : Fin k → Bool) :
    Fin (2 * k) → Fin (n - 1) → Fin (n - 1) :=
  fun c w =>
    if hc : c.val < k then P ⟨c.val, hc⟩ w
    else
      let i : Fin k := ⟨c.val - k, by have := c.isLt; omega⟩
      if S0 i then w else if w.val < 2 then ⟨0, by omega⟩ else w

private theorem mkVertexDelPart_sum {n k : Nat} (hn : 3 ≤ n)
    (P : Fin k → Fin (n - 1) → Fin (n - 1)) (S0 : Fin k → Bool) :
    sumFin (2 * k) (fun c => (n - 1) - numParts (mkVertexDelPart hn P S0 c)) +
      (setCard S0 + sumFin k (fun i => numParts (P i) - 1)) = k * (n - 1) := by
  rw [cm_sumFin_split2]
  have h1 : sumFin k (fun i => (n - 1) - numParts (mkVertexDelPart hn P S0 ⟨i.val, by have := i.isLt; omega⟩)) =
      sumFin k (fun i => (n - 1) - numParts (P i)) := by
    apply sumFin_congr; intro i
    have hpeq : mkVertexDelPart hn P S0 ⟨i.val, by have := i.isLt; omega⟩ = P i := by
      funext w; unfold mkVertexDelPart; simp [i.isLt]
    rw [hpeq]
  have h2 : sumFin k (fun i => (n - 1) - numParts (mkVertexDelPart hn P S0 ⟨k + i.val, by have := i.isLt; omega⟩)) =
      k - setCard S0 := by
    have hpt : ∀ i : Fin k,
        (n - 1) - numParts (mkVertexDelPart hn P S0 ⟨k + i.val, by have := i.isLt; omega⟩) =
        b2n (!S0 i) := by
      intro i
      let q := mkVertexDelPart hn P S0 ⟨k + i.val, by have := i.isLt; omega⟩
      have hqle : ∀ u : Fin (n - 1), (q u).val ≤ u.val := by
        intro u; unfold q mkVertexDelPart
        have hnot : ¬ (k + i.val < k) := by omega
        simp only [hnot, ↓reduceDIte]
        split
        · exact Nat.le_refl _
        · split
          · exact Nat.zero_le _
          · exact Nat.le_refl _
      have hqfix : ∀ w : Fin (n - 1), 2 ≤ w.val → q w = w := by
        intro w hw; unfold q mkVertexDelPart
        have hnot : ¬ (k + i.val < k) := by omega
        simp only [hnot, ↓reduceDIte]
        split
        · rfl
        · split
          · omega
          · rfl
      have hq2 := numParts_fin2_part (by omega : 2 ≤ n - 1) q hqle hqfix
      have hne_eq : (q ⟨0, by omega⟩ != q ⟨1, by omega⟩) = S0 i := by
        unfold q mkVertexDelPart
        have hnot : ¬ (k + i.val < k) := by omega
        have hi_eq : (⟨k + i.val - k, by have := i.isLt; omega⟩ : Fin k) = i :=
          Fin.ext (by dsimp only; omega)
        simp only [hnot, ↓reduceDIte, hi_eq]
        cases hS : S0 i
        · simp
        · simp only [↓reduceIte]
          exact (cm_fin_bne_iff _ _).mpr (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      rw [hq2, hne_eq]; cases S0 i <;> rfl
    have hsum_compl : sumFin k (fun i => b2n (!S0 i)) = setCard (setCompl S0) := by
      have hrec : ∀ (l : List (Fin k)), l.foldr (fun i acc => b2n (!S0 i) + acc) 0 =
          l.countP (setCompl S0) := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih => rw [List.foldr_cons, countP_cons_b2n, ih]; rfl
      exact hrec (List.finRange k)
    have hcompl := setCard_compl S0
    rw [sumFin_congr hpt, hsum_compl]; omega
  rw [h1, h2]
  have hcomp := cm_sumFin_sub_complement (by omega : 0 < n - 1) P
  have hle_k := setCard_le_n S0
  have hmul : k * (n - 1 - 1) + k = k * (n - 1) := by
    have : (n - 1 - 1) + 1 = n - 1 := by omega
    calc k * (n - 1 - 1) + k = k * (n - 1 - 1) + k * 1 := by rw [Nat.mul_one]
      _ = k * ((n - 1 - 1) + 1) := (Nat.mul_add k _ 1).symm
      _ = k * (n - 1) := by rw [this]
  omega

theorem vertexDeletion_fullRank_iff {n m k : Nat} (hn : 3 ≤ n) (v1 : Fin n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool)
    (inc : Fin m → Fin n → Bool) :
    (vertexDeletionMatroid hn v1 H0plus E_col inc).rank setUniv = k * (n - 1) ↔
      ∀ (P : Fin k → Fin (n - 1) → Fin (n - 1)) (S0 : Fin k → Bool),
        setCard S0 + sumFin k (fun i => numParts (P i) - 1) ≤
          setCard (vertexDelActive v1 H0plus E_col inc P S0) := by
  unfold vertexDeletionMatroid
  have hle_max : (loreaUnionMatroid (vertexDeletionInc hn v1 H0plus E_col inc)).rank setUniv ≤ k * (n - 1) := by
    let P0 : Fin k → Fin (n - 1) → Fin (n - 1) := fun _ _ => ⟨0, by omega⟩
    let S0 : Fin k → Bool := setEmpty
    let p0 := mkVertexDelPart hn P0 S0
    have hdu := loreaUnion_rank_le_dual (vertexDeletionInc hn v1 H0plus E_col inc) setUniv p0
    have hsum := mkVertexDelPart_sum hn P0 S0
    have hS0 : setCard S0 = 0 := setCard_empty k
    have hP0_np : ∀ i : Fin k, numParts (P0 i) = 1 := by
      intro i; unfold numParts P0
      have hcongr : (List.finRange (n - 1)).countP
          (fun c => (List.finRange (n - 1)).any (fun _ : Fin (n - 1) => (⟨0, by omega⟩ : Fin (n - 1)) == c)) =
          (List.finRange (n - 1)).countP (fun c => c == ⟨0, by omega⟩) := by
        apply countP_congr; intro c _
        cases hc : (c == ⟨0, by omega⟩)
        · cases hany : (List.finRange (n - 1)).any (fun _ : Fin (n - 1) => (⟨0, by omega⟩ : Fin (n - 1)) == c)
          · rfl
          · have ⟨_, _, h0c⟩ := (cm_list_any_eq_true _ _).mp hany
            have := beq_iff_eq.mp h0c; rw [← this, beq_self_eq_true] at hc; cases hc
        · exact (cm_list_any_eq_true _ _).mpr
            ⟨⟨0, by omega⟩, mem_finRange _, beq_iff_eq.mpr (beq_iff_eq.mp hc).symm⟩
      rw [hcongr, countP_finRange_beq]
    have hP0_sum : sumFin k (fun i => numParts (P0 i) - 1) = 0 := by
      rw [← sumFin_zero k]; exact sumFin_congr (fun i => by rw [hP0_np i])
    have hcr0 : eCross (vertexDeletionInc hn v1 H0plus E_col inc) setUniv p0 = 0 := by
      unfold eCross
      apply countP_eq_zero_of_false; intro h
      unfold setUniv; rw [Bool.true_and, vertexDel_crossesAny_eq hn v1 H0plus E_col inc p0 h]
      have hP0_eq : (fun i : Fin k => p0 ⟨i.val, by have := i.isLt; omega⟩) = P0 := by
        funext i w; unfold p0 mkVertexDelPart; simp [i.isLt]
      have hS0_eq : (fun i : Fin k =>
          p0 ⟨k + i.val, by have := i.isLt; omega⟩ ⟨0, by omega⟩ !=
          p0 ⟨k + i.val, by have := i.isLt; omega⟩ ⟨1, by omega⟩) = S0 := by
        funext i; unfold p0 mkVertexDelPart S0 setEmpty
        have hnot : ¬ (k + i.val < k) := by omega
        simp [hnot]
      rw [hP0_eq, hS0_eq]
      unfold vertexDelActive
      have hmp0 : ∀ q : Fin (n - 1) → Fin (n - 1), (∀ u v, q u = q v) →
          crossesPart (incDropV1 v1 inc) q h = false := by
        intro q hq
        cases hc : crossesPart (incDropV1 v1 inc) q h
        · rfl
        · exfalso; have ⟨u, v, _, _, hne⟩ := (cm_crossesPart_iff _ _ _).mp hc; exact hne (hq u v)
      have h1 := hmp0 (meetPart P0) (fun u v => (meetPart_eq_iff P0 u v).mpr (fun _ => rfl))
      have h2 : (List.finRange k).any S0 = false := by
        cases h0 : (List.finRange k).any S0
        · rfl
        · have ⟨_, _, hi⟩ := (cm_list_any_eq_true _ _).mp h0; cases hi
      have h3 : (List.finRange k).any (fun i =>
          E_col i h && ((inc h v1 && S0 i) || (!inc h v1 && crossesPart (incDropV1 v1 inc) (P0 i) h))) = false := by
        cases h0 : (List.finRange k).any _
        · rfl
        · have ⟨i, _, hi⟩ := (cm_list_any_eq_true _ _).mp h0
          rw [hmp0 (P0 i) (fun _ _ => rfl)] at hi
          unfold S0 setEmpty at hi; simp at hi
      rw [h1, h2, h3]; simp
    change sumFin (2 * k) (fun c => (n - 1) - numParts (p0 c)) +
      (setCard S0 + sumFin k (fun i => numParts (P0 i) - 1)) = k * (n - 1) at hsum
    rw [hS0, hP0_sum] at hsum
    rw [hcr0] at hdu
    omega
  constructor
  · intro hrk P S0
    let p := mkVertexDelPart hn P S0
    have hdu := loreaUnion_rank_le_dual (vertexDeletionInc hn v1 H0plus E_col inc) setUniv p
    have hsum : sumFin (2 * k) (fun c => (n - 1) - numParts (p c)) +
        (setCard S0 + sumFin k (fun i => numParts (P i) - 1)) = k * (n - 1) :=
      mkVertexDelPart_sum hn P S0
    have hecr : eCross (vertexDeletionInc hn v1 H0plus E_col inc) setUniv p =
        setCard (vertexDelActive v1 H0plus E_col inc P S0) := by
      unfold eCross setCard
      apply countP_congr; intro h _
      unfold setUniv; rw [Bool.true_and, vertexDel_crossesAny_eq hn v1 H0plus E_col inc p h]
      have hPeq : (fun i : Fin k => p ⟨i.val, by have := i.isLt; omega⟩) = P := by
        funext i w; unfold p mkVertexDelPart; simp [i.isLt]
      have hSeq : (fun i : Fin k =>
          p ⟨k + i.val, by have := i.isLt; omega⟩ ⟨0, by omega⟩ !=
          p ⟨k + i.val, by have := i.isLt; omega⟩ ⟨1, by omega⟩) = S0 := by
        funext i; unfold p mkVertexDelPart
        have hnot : ¬ (k + i.val < k) := by omega
        have hi_eq : (⟨k + i.val - k, by have := i.isLt; omega⟩ : Fin k) = i :=
          Fin.ext (by dsimp only; omega)
        simp only [hnot, ↓reduceDIte, hi_eq]
        cases hS : S0 i
        · simp
        · simp only [↓reduceIte]
          exact (cm_fin_bne_iff _ _).mpr (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      rw [hPeq, hSeq]
    rw [hecr, hrk] at hdu
    omega
  · intro hall
    have ⟨p, hple, hpiso, heq⟩ :=
      loreaUnion_rank_eq_min_partitions (vertexDeletionInc hn v1 H0plus E_col inc) setUniv
    let P : Fin k → Fin (n - 1) → Fin (n - 1) := fun i => p ⟨i.val, by have := i.isLt; omega⟩
    let S0 : Fin k → Bool := fun i =>
      p ⟨k + i.val, by have := i.isLt; omega⟩ ⟨0, by omega⟩ !=
      p ⟨k + i.val, by have := i.isLt; omega⟩ ⟨1, by omega⟩
    have hsum_eq : sumFin (2 * k) (fun c => (n - 1) - numParts (p c)) +
        (setCard S0 + sumFin k (fun i => numParts (P i) - 1)) = k * (n - 1) := by
      rw [cm_sumFin_split2]
      have h2 : sumFin k (fun i => (n - 1) - numParts (p ⟨k + i.val, by have := i.isLt; omega⟩)) =
          k - setCard S0 := by
        have hpt : ∀ i : Fin k,
            (n - 1) - numParts (p ⟨k + i.val, by have := i.isLt; omega⟩) = b2n (!S0 i) := by
          intro i
          have hfix : ∀ w : Fin (n - 1), 2 ≤ w.val →
              p ⟨k + i.val, by have := i.isLt; omega⟩ w = w := by
            intro w hw
            apply hpiso ⟨k + i.val, by have := i.isLt; omega⟩ w
            intro h u _ hincw
            unfold vertexDeletionInc at hincw
            have hnot : ¬ (k + i.val < k) := by omega
            simp only [hnot, ↓reduceDIte] at hincw
            have hw2 : w.val < 2 := of_decide_eq_true
              (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hincw).1).1
            omega
          have hq := numParts_fin2_part (by omega : 2 ≤ n - 1)
            (p ⟨k + i.val, by have := i.isLt; omega⟩)
            (hple ⟨k + i.val, by have := i.isLt; omega⟩) hfix
          rw [hq]; dsimp only [S0]
          cases (p ⟨k + i.val, by have := i.isLt; omega⟩ ⟨0, by omega⟩ !=
                 p ⟨k + i.val, by have := i.isLt; omega⟩ ⟨1, by omega⟩) <;> rfl
        have hsum_compl : sumFin k (fun i => b2n (!S0 i)) = setCard (setCompl S0) := by
          have hrec : ∀ (l : List (Fin k)), l.foldr (fun i acc => b2n (!S0 i) + acc) 0 =
              l.countP (setCompl S0) := by
            intro l
            induction l with
            | nil => rfl
            | cons x xs ih => rw [List.foldr_cons, countP_cons_b2n, ih]; rfl
          exact hrec (List.finRange k)
        have hcompl := setCard_compl S0
        rw [sumFin_congr hpt, hsum_compl]; omega
      rw [h2]
      have hcomp := cm_sumFin_sub_complement (by omega : 0 < n - 1) P
      dsimp only [P] at hcomp ⊢
      have hle_k := setCard_le_n S0
      have hmul : k * (n - 1 - 1) + k = k * (n - 1) := by
        have : (n - 1 - 1) + 1 = n - 1 := by omega
        calc k * (n - 1 - 1) + k = k * (n - 1 - 1) + k * 1 := by rw [Nat.mul_one]
          _ = k * ((n - 1 - 1) + 1) := (Nat.mul_add k _ 1).symm
          _ = k * (n - 1) := by rw [this]
      omega
    have hecr : eCross (vertexDeletionInc hn v1 H0plus E_col inc) setUniv p =
        setCard (vertexDelActive v1 H0plus E_col inc P S0) := by
      unfold eCross setCard
      apply countP_congr; intro h _
      unfold setUniv; rw [Bool.true_and]
      exact vertexDel_crossesAny_eq hn v1 H0plus E_col inc p h
    rw [hecr] at heq
    have hbound := hall P S0
    omega

theorem vertexDeletion_polymatroid_extend {n m k : Nat} (hn : 3 ≤ n) (v1 : Fin n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool)
    (inc : Fin m → Fin n → Bool)
    (hrank : (vertexDeletionMatroid hn v1 H0plus E_col inc).rank setUniv = k * (n - 1))
    (z : Fin m → Q) (hz0 : ∀ h, (0 : Q) ≤ z h) (hz1 : ∀ h, z h ≤ (1 : Q))
    (defBound : Q)
    (hdef : ∀ (P : Fin k → Fin (n - 1) → Fin (n - 1)) (S0 : Fin k → Bool),
      Q.ofNat (setCard S0 + sumFin k (fun i => numParts (P i) - 1)) -
        sumSubsetQ z (vertexDelActive v1 H0plus E_col inc P S0) ≤ defBound) :
    ∃ y1 y : Fin m → Q,
      InIndepPolytope (vertexDeletionMatroid hn v1 H0plus E_col inc) y1 ∧
      InBasePolytope (vertexDeletionMatroid hn v1 H0plus E_col inc) y ∧
      (∀ h, y1 h ≤ z h) ∧
      (∀ h, y1 h ≤ y h) ∧
      sumFinQ m (fun h => y h - y1 h) ≤ defBound := by
  have ⟨y1, p, hy1, hy1z, hple, hpiso, hlb⟩ :=
    loreaUnion_polymatroid_bound (vertexDeletionInc hn v1 H0plus E_col inc) z hz0 hz1
  have ⟨y, hy, h1y, hdiff⟩ :=
    polymatroid_base_extend (vertexDeletionMatroid hn v1 H0plus E_col inc) hy1
  let P : Fin k → Fin (n - 1) → Fin (n - 1) := fun i => p ⟨i.val, by have := i.isLt; omega⟩
  let S0 : Fin k → Bool := fun i =>
    p ⟨k + i.val, by have := i.isLt; omega⟩ ⟨0, by omega⟩ !=
    p ⟨k + i.val, by have := i.isLt; omega⟩ ⟨1, by omega⟩
  have hsum_z : sumSubsetQ z (crossesAny (vertexDeletionInc hn v1 H0plus E_col inc) p) =
      sumSubsetQ z (vertexDelActive v1 H0plus E_col inc P S0) :=
    sumSubsetQ_congr (fun h => by rw [vertexDel_crossesAny_eq hn v1 H0plus E_col inc p h])
  rw [hsum_z] at hlb
  have hsum_eq : sumFin (2 * k) (fun c => (n - 1) - numParts (p c)) +
      (setCard S0 + sumFin k (fun i => numParts (P i) - 1)) = k * (n - 1) := by
    rw [cm_sumFin_split2]
    have h2 : sumFin k (fun i => (n - 1) - numParts (p ⟨k + i.val, by have := i.isLt; omega⟩)) =
        k - setCard S0 := by
      have hpt : ∀ i : Fin k,
          (n - 1) - numParts (p ⟨k + i.val, by have := i.isLt; omega⟩) = b2n (!S0 i) := by
        intro i
        have hfix : ∀ w : Fin (n - 1), 2 ≤ w.val →
            p ⟨k + i.val, by have := i.isLt; omega⟩ w = w := by
          intro w hw
          apply hpiso ⟨k + i.val, by have := i.isLt; omega⟩ w
          intro h u _ hincw
          unfold vertexDeletionInc at hincw
          have hnot : ¬ (k + i.val < k) := by omega
          simp only [hnot, ↓reduceDIte] at hincw
          have hw2 : w.val < 2 := of_decide_eq_true
            (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hincw).1).1
          omega
        have hq := numParts_fin2_part (by omega : 2 ≤ n - 1)
          (p ⟨k + i.val, by have := i.isLt; omega⟩)
          (hple ⟨k + i.val, by have := i.isLt; omega⟩) hfix
        rw [hq]; dsimp only [S0]
        cases (p ⟨k + i.val, by have := i.isLt; omega⟩ ⟨0, by omega⟩ !=
               p ⟨k + i.val, by have := i.isLt; omega⟩ ⟨1, by omega⟩) <;> rfl
      have hsum_compl : sumFin k (fun i => b2n (!S0 i)) = setCard (setCompl S0) := by
        have hrec : ∀ (l : List (Fin k)), l.foldr (fun i acc => b2n (!S0 i) + acc) 0 =
            l.countP (setCompl S0) := by
          intro l
          induction l with
          | nil => rfl
          | cons x xs ih => rw [List.foldr_cons, countP_cons_b2n, ih]; rfl
        exact hrec (List.finRange k)
      have hcompl := setCard_compl S0
      rw [sumFin_congr hpt, hsum_compl]; omega
    rw [h2]
    have hcomp := cm_sumFin_sub_complement (by omega : 0 < n - 1) P
    dsimp only [P] at hcomp ⊢
    have hle_k := setCard_le_n S0
    have hmul : k * (n - 1 - 1) + k = k * (n - 1) := by
      have : (n - 1 - 1) + 1 = n - 1 := by omega
      calc k * (n - 1 - 1) + k = k * (n - 1 - 1) + k * 1 := by rw [Nat.mul_one]
        _ = k * ((n - 1 - 1) + 1) := (Nat.mul_add k _ 1).symm
        _ = k * (n - 1) := by rw [this]
    omega
  refine ⟨y1, y, hy1, hy, hy1z, h1y, ?_⟩
  rw [hdiff, hrank, ← hsum_eq, Q.ofNat_add]
  let A := Q.ofNat (sumFin (2 * k) (fun c => (n - 1) - numParts (p c)))
  let B := Q.ofNat (setCard S0 + sumFin k (fun i => numParts (P i) - 1))
  let C := sumSubsetQ z (vertexDelActive v1 H0plus E_col inc P S0)
  have hbound : A + B - sumFinQ m y1 ≤ B - C := by
    have hneg := Q.neg_le_neg hlb
    have hadd := Q.add_le_add_left hneg (A + B)
    have hrew : (A + B) + -(A + C) = B - C := by
      have hzero : (A + C) + (B - C) = A + B := by
        rw [Q.sub_eq_add_neg, Q.add_assoc A C, Q.add_comm C (B + -C),
            Q.add_assoc B (-C) C, Q.neg_add_cancel, Q.add_zero]
      have h1 := congrArg (· + -(A + C)) hzero
      rw [Q.add_comm (A + C) (B - C), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h1
      exact h1.symm
    rw [Q.sub_eq_add_neg (A + B) (sumFinQ m y1), ← hrew]
    exact hadd
  exact Q.le_trans hbound (hdef P S0)

private theorem trimReach_lift_skip {n m : Nat} (v1 : Fin n)
    {T : List (Fin m × Fin (n - 1) × Fin (n - 1))} {a b : Fin (n - 1)}
    (h : TrimReach T a b) :
    TrimReach (T.map (fun t => (t.1, skipVert v1 t.2.1, skipVert v1 t.2.2)))
      (skipVert v1 a) (skipVert v1 b) := by
  induction h with
  | refl z => exact TrimReach.refl (skipVert v1 z)
  | step e he hlink _ ih =>
    refine TrimReach.step (e.1, skipVert v1 e.2.1, skipVert v1 e.2.2)
      (List.mem_map.mpr ⟨e, he, rfl⟩) ?_ ih
    cases hlink with
    | inl h1 => exact Or.inl ⟨congrArg (skipVert v1) h1.1, congrArg (skipVert v1) h1.2⟩
    | inr h2 => exact Or.inr ⟨congrArg (skipVert v1) h2.1, congrArg (skipVert v1) h2.2⟩

private theorem trimReach_unlift_skip {n m : Nat} (v1 : Fin n)
    {T : List (Fin m × Fin (n - 1) × Fin (n - 1))} {a b : Fin (n - 1)}
    (h : TrimReach (T.map (fun t => (t.1, skipVert v1 t.2.1, skipVert v1 t.2.2)))
      (skipVert v1 a) (skipVert v1 b)) :
    TrimReach T a b := by
  have hgen : ∀ {x y : Fin n},
      TrimReach (T.map (fun t => (t.1, skipVert v1 t.2.1, skipVert v1 t.2.2))) x y →
      ∀ a b : Fin (n - 1), skipVert v1 a = x → skipVert v1 b = y → TrimReach T a b := by
    intro x y hr
    induction hr with
    | refl z =>
      intro a b ha hb
      have hab : a = b := skipVert_inj v1 (ha.trans hb.symm)
      subst hab; exact TrimReach.refl a
    | step f hf hlink _ ih =>
      intro a b ha hb
      have ⟨t, ht, htf⟩ := List.mem_map.mp hf
      subst htf
      cases hlink with
      | inl h1 =>
        have ha1 : a = t.2.1 := skipVert_inj v1 (ha.trans h1.1.symm)
        subst ha1
        exact TrimReach.step t ht (Or.inl ⟨rfl, rfl⟩) (ih t.2.2 b h1.2 hb)
      | inr h2 =>
        have ha2 : a = t.2.2 := skipVert_inj v1 (ha.trans h2.2.symm)
        subst ha2
        exact TrimReach.step t ht (Or.inr ⟨rfl, rfl⟩) (ih t.2.1 b h2.1 hb)
  exact hgen h a b rfl rfl

private theorem trimReach_leaf_retract {n m : Nat} (v1 w0 : Fin n) (e0 : Fin m)
    {F : List (Fin m × Fin n × Fin n)}
    (hno_v1 : ∀ f ∈ F, f.2.1 ≠ v1 ∧ f.2.2 ≠ v1)
    {x y : Fin n} (h : TrimReach ((e0, v1, w0) :: F) x y) :
    TrimReach F (if x = v1 then w0 else x) (if y = v1 then w0 else y) := by
  induction h with
  | refl z => exact TrimReach.refl _
  | step f hf hlink _ ih =>
    cases hf with
    | head =>
      cases hlink with
      | inl h1 =>
        dsimp only at h1
        rw [← h1.1]
        rw [← h1.2] at ih
        simp only [↓reduceIte]
        split at ih <;> exact ih
      | inr h2 =>
        dsimp only at h2
        rw [← h2.2]
        rw [← h2.1] at ih
        simp only [↓reduceIte] at ih
        split <;> exact ih
    | tail _ hf' =>
      have ⟨hf1, hf2⟩ := hno_v1 f hf'
      cases hlink with
      | inl h1 =>
        rw [← h1.1]
        rw [← h1.2] at ih
        simp only [hf1, ↓reduceIte]
        simp only [hf2, ↓reduceIte] at ih
        exact TrimReach.step f hf' (Or.inl ⟨rfl, rfl⟩) ih
      | inr h2 =>
        rw [← h2.2]
        rw [← h2.1] at ih
        simp only [hf2, ↓reduceIte]
        simp only [hf1, ↓reduceIte] at ih
        exact TrimReach.step f hf' (Or.inr ⟨rfl, rfl⟩) ih

private theorem cm_map_delElem_inj {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hinj : ∀ x y, f x = f y → x = y) (a : α) :
    ∀ l : List α, (delElem a l).map f = delElem (f a) (l.map f)
  | [] => rfl
  | x :: xs => by
    change (if x = a then delElem a xs else x :: delElem a xs).map f =
      if f x = f a then delElem (f a) (xs.map f) else f x :: delElem (f a) (xs.map f)
    cases decEq x a with
    | isTrue hxa =>
      subst hxa
      simp only [↓reduceIte]
      exact cm_map_delElem_inj f hinj x xs
    | isFalse hxa =>
      have hfne : f x ≠ f a := fun h => hxa (hinj x a h)
      simp only [hxa, hfne, ↓reduceIte, List.map_cons]
      exact congrArg (f x :: ·) (cm_map_delElem_inj f hinj a xs)

theorem vertexDeletion_base_to_trees {n m k : Nat} (hn : 3 ≤ n) (v1 : Fin n)
    (H0plus : Fin m → Bool) (E_col : Fin k → Fin m → Bool)
    (inc : Fin m → Fin n → Bool)
    (hloopless : ∀ h, (H0plus h = true ∨ ∃ i, E_col i h = true) →
      inc h v1 = true → ∃ w, w ≠ v1 ∧ inc h w = true)
    (hrank : (vertexDeletionMatroid hn v1 H0plus E_col inc).rank setUniv = k * (n - 1))
    {F : Fin m → Bool} (hF : (vertexDeletionMatroid hn v1 H0plus E_col inc).IsBase F) :
    ∃ (Tsub : Fin k → List (Fin m × Fin n × Fin n)) (fv : Fin k → Fin m × Fin n),
      (∀ i, ∀ e ∈ Tsub i,
        F e.1 = true ∧ (H0plus e.1 = true ∨ (E_col i e.1 = true ∧ inc e.1 v1 = false)) ∧
        inc e.1 e.2.1 = true ∧ inc e.1 e.2.2 = true ∧
        e.2.1 ≠ e.2.2 ∧ e.2.1 ≠ v1 ∧ e.2.2 ≠ v1) ∧
      (∀ i, (Tsub i).length = n - 2 ∧ TrimAcyclic (Tsub i) ∧
        ∀ x y : Fin n, x ≠ v1 → y ≠ v1 → TrimReach (Tsub i) x y) ∧
      (∀ i, F (fv i).1 = true ∧ (H0plus (fv i).1 = true ∨ E_col i (fv i).1 = true) ∧
        inc (fv i).1 v1 = true ∧ inc (fv i).1 (fv i).2 = true ∧ (fv i).2 ≠ v1) ∧
      (∀ i, (fv i).1 ∉ (Tsub i).map Prod.fst ∧ NoDup ((Tsub i).map Prod.fst)) ∧
      (∀ i j, i ≠ j → (fv i).1 ≠ (fv j).1 ∧ (fv i).1 ∉ (Tsub j).map Prod.fst ∧
        ∀ e1 ∈ Tsub i, ∀ e2 ∈ Tsub j, e1.1 ≠ e2.1) ∧
      (∀ h, F h = true ↔ ∃ i, h = (fv i).1 ∨ h ∈ (Tsub i).map Prod.fst) ∧
      (∀ i, let Ti := ((fv i).1, v1, (fv i).2) :: Tsub i
            Ti.length = n - 1 ∧ TrimConnected Ti ∧ TrimAcyclic Ti) := by
  let nv : Fin (2 * k) → Nat := fun c => if c.val < k then n - 1 else 2
  have hnv_pos : ∀ c, 0 < nv c := fun c => by unfold nv; split <;> omega
  have hnv_le : ∀ c, nv c ≤ n - 1 := fun c => by unfold nv; split <;> omega
  have hsupp : ∀ c h w, nv c ≤ w.val →
      vertexDeletionInc hn v1 H0plus E_col inc c h w = false := by
    intro c h w hw
    unfold nv at hw
    unfold vertexDeletionInc
    split
    · next hlt => simp [hlt] at hw; have := w.isLt; omega
    · next hge =>
      simp [hge] at hw
      have hwf : decide (w.val < 2) = false := by simp [show ¬ w.val < 2 by omega]
      rw [hwf]; rfl
  have hrk' : (vertexDeletionMatroid hn v1 H0plus E_col inc).rank setUniv =
      sumFin (2 * k) (fun c => nv c - 1) := by
    rw [cm_sumFin_split2]
    have h1 : sumFin k (fun i => nv ⟨i.val, by have := i.isLt; omega⟩ - 1) = k * (n - 2) := by
      rw [← cm_sumFin_const k (n - 2)]
      exact sumFin_congr (fun i => by unfold nv; simp only [i.isLt, ↓reduceIte]; omega)
    have h2 : sumFin k (fun i => nv ⟨k + i.val, by have := i.isLt; omega⟩ - 1) = k := by
      have h2a : sumFin k (fun i => nv ⟨k + i.val, by have := i.isLt; omega⟩ - 1) = sumFin k (fun _ => 1) :=
        sumFin_congr (fun i => by dsimp only [nv]; split <;> omega)
      rw [h2a, cm_sumFin_const, Nat.mul_one]
    rw [h1, h2, hrank]
    have : (n - 2) + 1 = n - 1 := by omega
    calc k * (n - 1) = k * ((n - 2) + 1) := by rw [this]
      _ = k * (n - 2) + k * 1 := Nat.mul_add k (n - 2) 1
      _ = k * (n - 2) + k := by rw [Nat.mul_one]
  have ⟨T, hval, hnd, hdisj, hpart, htrees⟩ :=
    loreaUnion_base_to_trees (vertexDeletionInc hn v1 H0plus E_col inc)
      nv hnv_pos hnv_le hsupp hrk' hF
  let liftEdge : Fin m × Fin (n - 1) × Fin (n - 1) → Fin m × Fin n × Fin n :=
    fun t => (t.1, skipVert v1 t.2.1, skipVert v1 t.2.2)
  have hlift_inj : ∀ a b, liftEdge a = liftEdge b → a = b := by
    intro a b hab
    dsimp only [liftEdge] at hab
    injection hab with h1 h23
    injection h23 with h2 h3
    have ha2 := skipVert_inj v1 h2
    have ha3 := skipVert_inj v1 h3
    cases a with | mk a1 a23 =>
      cases a23 with | mk a2 a3 =>
        cases b with | mk b1 b23 =>
          cases b23 with | mk b2 b3 =>
            dsimp only at h1 ha2 ha3; subst h1; subst ha2; subst ha3; rfl
  let Tsub : Fin k → List (Fin m × Fin n × Fin n) :=
    fun i => (T ⟨i.val, by have := i.isLt; omega⟩).map liftEdge
  have hsingle : ∀ i : Fin k,
      ∃ e : Fin m, T ⟨k + i.val, by have := i.isLt; omega⟩ ≠ [] ∧
        (∀ t ∈ T ⟨k + i.val, by have := i.isLt; omega⟩, t.1 = e) ∧
        F e = true ∧ (H0plus e = true ∨ E_col i e = true) ∧ inc e v1 = true := by
    intro i
    have hlen : (T ⟨k + i.val, by have := i.isLt; omega⟩).length = 1 := by
      have hl := (htrees ⟨k + i.val, by have := i.isLt; omega⟩).1
      unfold nv at hl
      have hnot : ¬ (k + i.val < k) := by omega
      simp [hnot] at hl
      exact hl
    cases ht : T ⟨k + i.val, by have := i.isLt; omega⟩ with
    | nil => rw [ht] at hlen; simp at hlen
    | cons t0 rest =>
      rw [ht] at hlen
      have hrest : rest = [] := by cases rest with | nil => rfl | cons _ _ => simp at hlen
      subst hrest
      have ht0_mem : t0 ∈ T ⟨k + i.val, by have := i.isLt; omega⟩ := by rw [ht]; exact List.Mem.head _
      have ⟨hFt0, hinc1, _, _, _, _⟩ := hval ⟨k + i.val, by have := i.isLt; omega⟩ t0 ht0_mem
      unfold vertexDeletionInc at hinc1
      have hnot : ¬ (k + i.val < k) := by omega
      have hi_eq : (⟨k + i.val - k, by have := i.isLt; omega⟩ : Fin k) = i :=
        Fin.ext (by dsimp only; omega)
      simp only [hnot, ↓reduceDIte, hi_eq] at hinc1
      have ⟨h1, hincv1⟩ := Bool.and_eq_true_iff.mp hinc1
      have ⟨_, hor⟩ := Bool.and_eq_true_iff.mp h1
      refine ⟨t0.1, (by intro h; cases h), fun t htm => ?_, hFt0,
              Bool.or_eq_true_iff.mp hor, hincv1⟩
      cases htm with | head => rfl | tail _ hc => cases hc
  let fe : Fin k → Fin m := fun i => Classical.choose (hsingle i)
  have hfe_spec : ∀ i : Fin k,
      T ⟨k + i.val, by have := i.isLt; omega⟩ ≠ [] ∧
      (∀ t ∈ T ⟨k + i.val, by have := i.isLt; omega⟩, t.1 = fe i) ∧
      F (fe i) = true ∧ (H0plus (fe i) = true ∨ E_col i (fe i) = true) ∧ inc (fe i) v1 = true :=
    fun i => Classical.choose_spec (hsingle i)
  have hfe_mem : ∀ i : Fin k, fe i ∈ (T ⟨k + i.val, by have := i.isLt; omega⟩).map Prod.fst := by
    intro i
    have ⟨hne, hall, _, _, _⟩ := hfe_spec i
    cases ht : T ⟨k + i.val, by have := i.isLt; omega⟩ with
    | nil => exact absurd ht hne
    | cons t0 _ =>
      have ht0 : t0.1 = fe i := hall t0 (by rw [ht]; exact List.Mem.head _)
      rw [← ht0]; exact List.Mem.head _
  have hfe_mem_any : ∀ i : Fin k, H0plus (fe i) = true ∨ ∃ j, E_col j (fe i) = true := fun i =>
    match (hfe_spec i).2.2.2.1 with
    | Or.inl h => Or.inl h
    | Or.inr h => Or.inr ⟨i, h⟩
  let fw : Fin k → Fin n := fun i =>
    Classical.choose (hloopless (fe i) (hfe_mem_any i) (hfe_spec i).2.2.2.2)
  have hfw_spec : ∀ i : Fin k, fw i ≠ v1 ∧ inc (fe i) (fw i) = true := fun i =>
    Classical.choose_spec (hloopless (fe i) (hfe_mem_any i) (hfe_spec i).2.2.2.2)
  let fv : Fin k → Fin m × Fin n := fun i => (fe i, fw i)
  have hTsub_val : ∀ i, ∀ e ∈ Tsub i,
      F e.1 = true ∧ (H0plus e.1 = true ∨ (E_col i e.1 = true ∧ inc e.1 v1 = false)) ∧
      inc e.1 e.2.1 = true ∧ inc e.1 e.2.2 = true ∧
      e.2.1 ≠ e.2.2 ∧ e.2.1 ≠ v1 ∧ e.2.2 ≠ v1 := by
    intro i e he
    have ⟨t, ht, hte⟩ := List.mem_map.mp he
    subst hte
    have ⟨hFt, hinc1, hinc2, hne, _, _⟩ := hval ⟨i.val, by have := i.isLt; omega⟩ t ht
    unfold vertexDeletionInc at hinc1 hinc2
    simp only [i.isLt, ↓reduceDIte] at hinc1 hinc2
    have ⟨hor, hu⟩ := Bool.and_eq_true_iff.mp hinc1
    have ⟨_, hv⟩ := Bool.and_eq_true_iff.mp hinc2
    have hact : H0plus t.1 = true ∨ (E_col i t.1 = true ∧ inc t.1 v1 = false) := by
      cases Bool.or_eq_true_iff.mp hor with
      | inl hH => exact Or.inl hH
      | inr hEn =>
        have ⟨hE, hnb⟩ := Bool.and_eq_true_iff.mp hEn
        refine Or.inr ⟨hE, ?_⟩
        cases hv1 : inc t.1 v1 with | false => rfl | true => rw [hv1] at hnb; cases hnb
    exact ⟨hFt, hact, hu, hv, fun h => hne (skipVert_inj v1 h),
           skipVert_ne v1 t.2.1, skipVert_ne v1 t.2.2⟩
  have hTsub_map_fst : ∀ i : Fin k,
      (Tsub i).map Prod.fst = (T ⟨i.val, by have := i.isLt; omega⟩).map Prod.fst := by
    intro i; unfold Tsub; rw [List.map_map]; rfl
  have hTsub_props : ∀ i, (Tsub i).length = n - 2 ∧ TrimAcyclic (Tsub i) ∧
      ∀ x y : Fin n, x ≠ v1 → y ≠ v1 → TrimReach (Tsub i) x y := by
    intro i
    have ⟨hlen, hconn, hacyc⟩ := htrees ⟨i.val, by have := i.isLt; omega⟩
    have hlen' : (Tsub i).length = n - 2 := by
      unfold Tsub; rw [List.length_map, hlen]; unfold nv; simp only [i.isLt, ↓reduceIte]; omega
    have hacyc' : TrimAcyclic (Tsub i) := by
      refine ⟨noDup_map_of_inj hlift_inj hacyc.1, ?_⟩
      intro e he hreach
      have ⟨t, ht, hte⟩ := List.mem_map.mp he
      subst hte
      have hdel : delElem (liftEdge t) (Tsub i) = (delElem t (T ⟨i.val, by have := i.isLt; omega⟩)).map liftEdge :=
        (cm_map_delElem_inj liftEdge hlift_inj t _).symm
      rw [hdel] at hreach
      exact hacyc.2 t ht (trimReach_unlift_skip v1 hreach)
    have hconn' : ∀ x y : Fin n, x ≠ v1 → y ≠ v1 → TrimReach (Tsub i) x y := by
      intro x y hx hy
      have ⟨a, ha⟩ := skipVert_surj v1 hx
      have ⟨b, hb⟩ := skipVert_surj v1 hy
      rw [← ha, ← hb]
      have hna : a.val < nv ⟨i.val, by have := i.isLt; omega⟩ := by
        unfold nv; simp only [i.isLt, ↓reduceIte]; exact a.isLt
      have hnb : b.val < nv ⟨i.val, by have := i.isLt; omega⟩ := by
        unfold nv; simp only [i.isLt, ↓reduceIte]; exact b.isLt
      exact trimReach_lift_skip v1 (hconn a b hna hnb)
    exact ⟨hlen', hacyc', hconn'⟩
  have hfv_not_Tsub : ∀ i j : Fin k, (fv i).1 ∉ (Tsub j).map Prod.fst := by
    intro i j hm
    rw [hTsub_map_fst j] at hm
    have ⟨t2, ht2, ht2h⟩ := List.mem_map.mp hm
    have ⟨t1, ht1, ht1h⟩ := List.mem_map.mp (hfe_mem i)
    have hne : (⟨k + i.val, by have := i.isLt; omega⟩ : Fin (2 * k)) ≠
               ⟨j.val, by have := j.isLt; omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    exact hdisj _ _ hne t1 ht1 t2 ht2 (ht1h.trans ht2h.symm)
  refine ⟨Tsub, fv, hTsub_val, hTsub_props,
    fun i => ⟨(hfe_spec i).2.2.1, (hfe_spec i).2.2.2.1, (hfe_spec i).2.2.2.2,
              (hfw_spec i).2, (hfw_spec i).1⟩,
    fun i => ⟨hfv_not_Tsub i i, by rw [hTsub_map_fst i]; exact hnd _⟩,
    ?_, ?_, ?_⟩
  · intro i j hij
    refine ⟨?_, hfv_not_Tsub i j, ?_⟩
    · intro heq
      have ⟨t1, ht1, ht1h⟩ := List.mem_map.mp (hfe_mem i)
      have ⟨t2, ht2, ht2h⟩ := List.mem_map.mp (hfe_mem j)
      have hne : (⟨k + i.val, by have := i.isLt; omega⟩ : Fin (2 * k)) ≠
                 ⟨k + j.val, by have := j.isLt; omega⟩ := by
        intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      exact hdisj _ _ hne t1 ht1 t2 ht2 (ht1h.trans (heq.trans ht2h.symm))
    · intro e1 he1 e2 he2
      have ⟨t1, ht1, ht1e⟩ := List.mem_map.mp he1
      have ⟨t2, ht2, ht2e⟩ := List.mem_map.mp he2
      subst ht1e; subst ht2e
      have hne : (⟨i.val, by have := i.isLt; omega⟩ : Fin (2 * k)) ≠
                 ⟨j.val, by have := j.isLt; omega⟩ := by
        intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      exact hdisj _ _ hne t1 ht1 t2 ht2
  · intro h
    rw [hpart h]
    constructor
    · intro ⟨c, hc⟩
      cases Nat.lt_or_ge c.val k with
      | inl hlt =>
        let i : Fin k := ⟨c.val, hlt⟩
        have hceq : c = ⟨i.val, by have := i.isLt; omega⟩ := Fin.ext rfl
        rw [hceq, ← hTsub_map_fst i] at hc
        exact ⟨i, Or.inr hc⟩
      | inr hge =>
        let i : Fin k := ⟨c.val - k, by have := c.isLt; omega⟩
        have hceq : c = ⟨k + i.val, by have := i.isLt; omega⟩ := Fin.ext (by dsimp only [i]; omega)
        rw [hceq] at hc
        have ⟨t, ht, hth⟩ := List.mem_map.mp hc
        exact ⟨i, Or.inl (hth.symm.trans ((hfe_spec i).2.1 t ht))⟩
    · intro ⟨i, hi⟩
      cases hi with
      | inl heq => subst heq; exact ⟨⟨k + i.val, by have := i.isLt; omega⟩, hfe_mem i⟩
      | inr hm =>
        rw [hTsub_map_fst i] at hm
        exact ⟨⟨i.val, by have := i.isLt; omega⟩, hm⟩
  · intro i
    dsimp only
    let e0 : Fin m × Fin n × Fin n := ((fv i).1, v1, (fv i).2)
    have ⟨hlen_sub, hacyc_sub, hconn_sub⟩ := hTsub_props i
    have hno_v1 : ∀ f ∈ Tsub i, f.2.1 ≠ v1 ∧ f.2.2 ≠ v1 :=
      fun f hf => ⟨(hTsub_val i f hf).2.2.2.2.2.1, (hTsub_val i f hf).2.2.2.2.2.2⟩
    have htrans : ∀ {L : List (Fin m × Fin n × Fin n)} {a b c : Fin n},
        TrimReach L a b → TrimReach L b c → TrimReach L a c := by
      intro L a b c h1 h2
      induction h1 with
      | refl _ => exact h2
      | step e he hl _ ih => exact TrimReach.step e he hl (ih h2)
    have hmono : ∀ {a b : Fin n}, TrimReach (Tsub i) a b → TrimReach (e0 :: Tsub i) a b := by
      intro a b hr
      induction hr with
      | refl z => exact TrimReach.refl z
      | step e he hl _ ih => exact TrimReach.step e (List.Mem.tail _ he) hl ih
    have hconn_i : TrimConnected (e0 :: Tsub i) := by
      intro x y
      have hv1_w : TrimReach (e0 :: Tsub i) v1 (fv i).2 :=
        TrimReach.step e0 (List.Mem.head _) (Or.inl ⟨rfl, rfl⟩) (TrimReach.refl _)
      have hw_v1 : TrimReach (e0 :: Tsub i) (fv i).2 v1 :=
        TrimReach.step e0 (List.Mem.head _) (Or.inr ⟨rfl, rfl⟩) (TrimReach.refl _)
      cases decEq x v1 with
      | isTrue hx =>
        rw [hx]
        cases decEq y v1 with
        | isTrue hy => rw [hy]; exact TrimReach.refl v1
        | isFalse hy => exact htrans hv1_w (hmono (hconn_sub (fv i).2 y (hfw_spec i).1 hy))
      | isFalse hx =>
        cases decEq y v1 with
        | isTrue hy => rw [hy]; exact htrans (hmono (hconn_sub x (fv i).2 hx (hfw_spec i).1)) hw_v1
        | isFalse hy => exact hmono (hconn_sub x y hx hy)
    have he0_not : e0 ∉ Tsub i := fun hm =>
      hfv_not_Tsub i i (List.mem_map.mpr ⟨e0, hm, rfl⟩)
    have hdel_not : ∀ {α : Type} [DecidableEq α] {a : α} {l : List α}, a ∉ l → delElem a l = l := by
      intro α _ a l
      induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hnot
        have hxa : x ≠ a := fun h => hnot (h ▸ List.Mem.head _)
        have hxs : a ∉ xs := fun h => hnot (List.Mem.tail _ h)
        change (if x = a then delElem a xs else x :: delElem a xs) = x :: xs
        simp only [hxa, ↓reduceIte]
        exact congrArg (x :: ·) (ih hxs)
    have hacyc_i : TrimAcyclic (e0 :: Tsub i) := by
      refine ⟨.cons he0_not hacyc_sub.1, ?_⟩
      intro e he hreach
      cases he with
      | head =>
        have hdel : delElem e0 (e0 :: Tsub i) = Tsub i := by
          change (if e0 = e0 then delElem e0 (Tsub i) else _) = Tsub i
          simp only [↓reduceIte]
          exact hdel_not he0_not
        rw [hdel] at hreach
        have hstay : ∀ {a b : Fin n}, TrimReach (Tsub i) a b → a = v1 → b = v1 := by
          intro a b hr
          induction hr with
          | refl _ => intro h; exact h
          | step f hf hlink _ _ =>
            intro ha
            have ⟨hf1, hf2⟩ := hno_v1 f hf
            cases hlink with
            | inl h1 => exact absurd (h1.1.trans ha) hf1
            | inr h2 => exact absurd (h2.2.trans ha) hf2
        exact (hfw_spec i).1 (hstay hreach rfl)
      | tail _ he' =>
        have hne : e0 ≠ e := fun h => he0_not (h ▸ he')
        have hdel : delElem e (e0 :: Tsub i) = e0 :: delElem e (Tsub i) := by
          change (if e0 = e then delElem e (Tsub i) else e0 :: delElem e (Tsub i)) = _
          simp only [hne, ↓reduceIte]
        rw [hdel] at hreach
        have hno_del : ∀ f ∈ delElem e (Tsub i), f.2.1 ≠ v1 ∧ f.2.2 ≠ v1 := by
          intro f hf
          have hmem : ∀ {l : List (Fin m × Fin n × Fin n)}, f ∈ delElem e l → f ∈ l := by
            intro l
            induction l with
            | nil => intro h; exact (nomatch h)
            | cons x xs ih =>
              intro h
              change f ∈ (if x = e then delElem e xs else x :: delElem e xs) at h
              split at h
              · exact List.Mem.tail _ (ih h)
              · cases h with | head => exact List.Mem.head _ | tail _ h' => exact List.Mem.tail _ (ih h')
          exact hno_v1 f (hmem hf)
        have hret := trimReach_leaf_retract v1 (fv i).2 (fv i).1 hno_del hreach
        have ⟨he1, he2⟩ := hno_v1 e he'
        simp only [he1, he2, ↓reduceIte] at hret
        exact hacyc_sub.2 e he' hret
    exact ⟨by simp only [List.length_cons, hlen_sub]; omega, hconn_i, hacyc_i⟩

/-! ## 4. Lemma 5.1 Coloop / `B_max` Structure (Branch L of Claim C) -/

/-- Drop vertex `v1` from a single hyperedge `e0`. -/
def dropV1Inc {n m : Nat} (v1 : Fin n) (e0 : Fin m) (inc : Fin m → Fin n → Bool) :
    Fin m → Fin n → Bool :=
  fun h v => if h = e0 ∧ v = v1 then false else inc h v

private theorem setCard_three_exhaust {n : Nat} {A : Fin n → Bool}
    (hcard : setCard A = 3) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : A a = true) (hb : A b = true) (hc : A c = true) :
    ∀ z : Fin n, A z = true → z = a ∨ z = b ∨ z = c := by
  have h1 := countP_remove_two A (noDup_finRange n) (mem_finRange a) (mem_finRange b) hab
  have h2 := countP_remove_one (fun x => ((x != a) && (x != b)) && A x)
    (noDup_finRange n) (mem_finRange c)
  have hca : (c != a) = true := (cm_fin_bne_iff c a).mpr hac.symm
  have hcb : (c != b) = true := (cm_fin_bne_iff c b).mpr hbc.symm
  rw [hca, hcb, hc] at h2
  rw [ha, hb] at h1
  unfold setCard at hcard
  have hzero : (List.finRange n).countP
      (fun x => (x != c) && (((x != a) && (x != b)) && A x)) = 0 := by
    unfold b2n at h1 h2; simp at h1 h2; omega
  intro z hz
  cases decEq z a with
  | isTrue hza => exact Or.inl hza
  | isFalse hza =>
    cases decEq z b with
    | isTrue hzb => exact Or.inr (Or.inl hzb)
    | isFalse hzb =>
      cases decEq z c with
      | isTrue hzc => exact Or.inr (Or.inr hzc)
      | isFalse hzc =>
        exfalso
        have hpos : 0 < (List.finRange n).countP
            (fun x => (x != c) && (((x != a) && (x != b)) && A x)) := by
          apply (countP_pos_iff _ _).mpr
          refine ⟨z, mem_finRange z, ?_⟩
          rw [(cm_fin_bne_iff z c).mpr hzc, (cm_fin_bne_iff z a).mpr hza,
              (cm_fin_bne_iff z b).mpr hzb, hz]; rfl
        omega

private theorem numParts_three_exhaust {n : Nat} {p : Fin n → Fin n}
    (hnp : numParts p = 3) {a b c : Fin n}
    (hab : p a ≠ p b) (hac : p a ≠ p c) (hbc : p b ≠ p c) :
    ∀ z : Fin n, p z = p a ∨ p z = p b ∨ p z = p c := by
  let img : Fin n → Bool := fun d => (List.finRange n).any (fun x => p x == d)
  have hcard : setCard img = 3 := hnp
  have ha : img (p a) = true := (cm_list_any_eq_true _ _).mpr ⟨a, mem_finRange a, beq_iff_eq.mpr rfl⟩
  have hb : img (p b) = true := (cm_list_any_eq_true _ _).mpr ⟨b, mem_finRange b, beq_iff_eq.mpr rfl⟩
  have hc : img (p c) = true := (cm_list_any_eq_true _ _).mpr ⟨c, mem_finRange c, beq_iff_eq.mpr rfl⟩
  intro z
  have hz : img (p z) = true := (cm_list_any_eq_true _ _).mpr ⟨z, mem_finRange z, beq_iff_eq.mpr rfl⟩
  exact setCard_three_exhaust hcard hab hac hbc ha hb hc (p z) hz

private theorem numParts_le_two_of_two_vals {n : Nat} {p : Fin n → Fin n} (d1 d2 : Fin n)
    (hall : ∀ z : Fin n, p z = d1 ∨ p z = d2) : numParts p ≤ 2 := by
  unfold numParts
  have hle : (List.finRange n).countP (fun c => (List.finRange n).any (fun x => p x == c)) ≤
      (List.finRange n).countP (fun c => (c == d1) || (c == d2)) := by
    apply countP_le_of_imp
    intro c hc
    have ⟨x, _, hpx⟩ := (cm_list_any_eq_true _ _).mp hc
    have heq := beq_iff_eq.mp hpx
    cases hall x with
    | inl h1 => rw [← heq, h1, beq_self_eq_true]; rfl
    | inr h2 => rw [← heq, h2, beq_self_eq_true, Bool.or_true]
  have h2 : (List.finRange n).countP (fun c => (c == d1) || (c == d2)) ≤
      (List.finRange n).countP (fun c => c == d1) + (List.finRange n).countP (fun c => c == d2) := by
    have hrec : ∀ l : List (Fin n),
        l.countP (fun c => (c == d1) || (c == d2)) ≤
        l.countP (fun c => c == d1) + l.countP (fun c => c == d2) := by
      intro l
      induction l with
      | nil => exact Nat.le_refl 0
      | cons x xs ih =>
        rw [countP_cons_b2n, countP_cons_b2n, countP_cons_b2n]
        unfold b2n; cases (x == d1) <;> cases (x == d2) <;> simp <;> omega
    exact hrec (List.finRange n)
  rw [countP_finRange_beq d1, countP_finRange_beq d2] at h2
  omega

/-- **Lemma 5.1 (Coloop / `B_max` Structure of Greedy Smart Drop-`v1`)** from `reference/simplified_proof_v1.md`. -/
theorem smartDrop_coloop_structure {n m k : Nat} (hn : 3 ≤ n) (v1 : Fin n)
    (H0plusD : Fin m → Bool) (E_col : Fin k → Fin m → Bool)
    (hdisj_H : ∀ i h, H0plusD h = true → E_col i h = false)
    (hdisj_E : ∀ i j, i ≠ j → ∀ h, E_col i h = true → E_col j h = false)
    (inc : Fin m → Fin n → Bool)
    (hrank : (childAtomMatroid H0plusD E_col inc).rank setUniv = k * (n - 1))
    (R : Fin m → Bool)
    (hR_sub : ∀ e, R e = true →
      H0plusD e = true ∧ inc e v1 = true ∧ setCard (inc e) = 3 ∧
      (childAtomMatroid H0plusD E_col (dropV1Inc v1 e inc)).rank setUniv < k * (n - 1)) :
    ∃ (Bmax : Fin m → Bool) (Qi : Fin k → Fin n → Fin n),
      let Q := meetPart Qi
      setSub R Bmax ∧
      (∀ h, Bmax h = true ↔
        (H0plusD h = true ∧ crossesPart inc Q h = true) ∨
        ∃ i : Fin k, E_col i h = true ∧ crossesPart inc (Qi i) h = true) ∧
      setCard Bmax = sumFin k (fun i => numParts (Qi i) - 1) ∧
      setCard Bmax = eCross1 inc H0plusD Q + sumFin k (fun i => eCross1 inc (E_col i) (Qi i)) ∧
      (numParts Q = 2 → setCard R ≤ eCross1 inc H0plusD Q ∧ eCross1 inc H0plusD Q ≤ k) ∧
      (numParts Q = 3 →
        (∃ e, R e = true ∧
          ∃ x y : Fin n, inc e x = true ∧ inc e y = true ∧
            Q v1 ≠ Q x ∧ Q v1 ≠ Q y ∧ Q x ≠ Q y) →
        setCard R ≤ k) := by
  let Mi : Fin k → Matroid m := fun i => loreaMatroid (cmChildAtomInc H0plusD E_col inc i)
  let f : (Fin m → Bool) → Nat := fun B =>
    setCard B + sumFin k (fun i => (Mi i).rank (setCompl B))
  have hf_ge : ∀ B : Fin m → Bool, k * (n - 1) ≤ f B := by
    intro B
    have hle := loreaUnion_rank_le_edmonds (cmChildAtomInc H0plusD E_col inc) setUniv B (setSub_univ B)
    have hdiff : ∀ i : Fin k, (Mi i).rank (setDiff setUniv B) = (Mi i).rank (setCompl B) :=
      fun i => (Mi i).rank_congr (fun e => by unfold setDiff setUniv setCompl; rfl)
    have hsum : sumFin k (fun i => (Mi i).rank (setDiff setUniv B)) =
        sumFin k (fun i => (Mi i).rank (setCompl B)) := sumFin_congr hdiff
    rw [hsum] at hle
    change (childAtomMatroid H0plusD E_col inc).rank setUniv ≤ f B at hle
    omega
  have hf_ex : ∃ B : Fin m → Bool, f B = k * (n - 1) := by
    have ⟨B, _, heq⟩ := loreaUnion_rank_eq_edmonds (cmChildAtomInc H0plusD E_col inc) setUniv
    have hdiff : ∀ i : Fin k, (Mi i).rank (setDiff setUniv B) = (Mi i).rank (setCompl B) :=
      fun i => (Mi i).rank_congr (fun e => by unfold setDiff setUniv setCompl; rfl)
    refine ⟨B, ?_⟩
    unfold f
    rw [← sumFin_congr hdiff]
    exact heq.trans hrank
  have hf_sub : ∀ A B, f (setInter A B) + f (setUnion A B) ≤ f A + f B := by
    intro A B
    unfold f
    have hcard := setCard_union_inter A B
    have hsum : sumFin k (fun i => (Mi i).rank (setCompl (setInter A B))) +
        sumFin k (fun i => (Mi i).rank (setCompl (setUnion A B))) ≤
        sumFin k (fun i => (Mi i).rank (setCompl A)) +
        sumFin k (fun i => (Mi i).rank (setCompl B)) := by
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_le; intro i
      have h1 : ∀ e, setCompl (setInter A B) e = setUnion (setCompl A) (setCompl B) e := by
        intro e; dsimp only [setCompl, setInter, setUnion]; cases A e <;> cases B e <;> rfl
      have h2 : ∀ e, setCompl (setUnion A B) e = setInter (setCompl A) (setCompl B) e := by
        intro e; dsimp only [setCompl, setInter, setUnion]; cases A e <;> cases B e <;> rfl
      rw [(Mi i).rank_congr h1, (Mi i).rank_congr h2]
      have hs := (Mi i).rank_submod (setCompl A) (setCompl B)
      omega
    omega
  have ⟨Bmax, hBmax_min, hBmax_max⟩ := exists_max_minimizer_submod f hf_sub
  have hBmax_val : f Bmax = k * (n - 1) := by
    have ⟨B0, hB0⟩ := hf_ex
    have h1 := hf_ge Bmax
    have h2 := hBmax_min B0
    omega
  let Xmin : Fin m → Bool := setCompl Bmax
  -- Part 1 witness lemma: every `e ∈ R` yields a tight `Be` with `Be e = false`,
  -- `f (setInsert e Be) = k*(n-1)`, `f' Be = k*(n-1) - 1`, and rank equality on `M'_i`.
  have hdrop_wit : ∀ e : Fin m, R e = true →
      ∃ Be : Fin m → Bool,
        Be e = false ∧
        f (setInsert e Be) = k * (n - 1) ∧
        setCard Be + sumFin k (fun i =>
          (loreaMatroid (cmChildAtomInc H0plusD E_col (dropV1Inc v1 e inc) i)).rank (setCompl Be)) + 1 =
          k * (n - 1) ∧
        ∀ i : Fin k,
          (loreaMatroid (cmChildAtomInc H0plusD E_col (dropV1Inc v1 e inc) i)).rank
            (setCompl (setInsert e Be)) =
          (loreaMatroid (cmChildAtomInc H0plusD E_col (dropV1Inc v1 e inc) i)).rank (setCompl Be) := by
    intro e heR
    let inc' := dropV1Inc v1 e inc
    let Mi' : Fin k → Matroid m := fun i => loreaMatroid (cmChildAtomInc H0plusD E_col inc' i)
    have hlt := (hR_sub e heR).2.2.2
    have ⟨Be, _, hBe_eq⟩ := loreaUnion_rank_eq_edmonds (cmChildAtomInc H0plusD E_col inc') setUniv
    have hdiff' : ∀ i : Fin k, (Mi' i).rank (setDiff setUniv Be) = (Mi' i).rank (setCompl Be) :=
      fun i => (Mi' i).rank_congr (fun h => by unfold setDiff setUniv setCompl; rfl)
    have hf'_Be_lt : setCard Be + sumFin k (fun i => (Mi' i).rank (setCompl Be)) < k * (n - 1) := by
      rw [← sumFin_congr hdiff']
      have h1 : setCard Be + sumFin k (fun i => (Mi' i).rank (setDiff setUniv Be)) =
          (childAtomMatroid H0plusD E_col (dropV1Inc v1 e inc)).rank setUniv := hBe_eq
      omega
    have hBee : Be e = false := by
      cases h : Be e
      · rfl
      · exfalso
        have hcongr : ∀ i : Fin k, (Mi i).rank (setCompl Be) = (Mi' i).rank (setCompl Be) := by
          intro i
          apply lorea_rank_congr_on
          intro h' hh'
          have hne : h' ≠ e := by
            intro heq; subst heq; unfold setCompl at hh'; rw [h] at hh'; cases hh'
          funext v; unfold cmChildAtomInc inc' dropV1Inc
          simp [hne]
        have hfBe : f Be = setCard Be + sumFin k (fun i => (Mi' i).rank (setCompl Be)) := by
          unfold f; rw [sumFin_congr hcongr]
        have hge := hf_ge Be
        omega
    let BePlus := setInsert e Be
    have hcard_plus : setCard BePlus = setCard Be + 1 := setCard_insert_of_false hBee
    have hcongr_minus : ∀ i : Fin k, (Mi i).rank (setCompl BePlus) = (Mi' i).rank (setCompl BePlus) := by
      intro i
      apply lorea_rank_congr_on
      intro h' hh'
      have hne : h' ≠ e := by
        intro heq; subst heq; unfold setCompl BePlus setInsert at hh'
        rw [beq_self_eq_true] at hh'; cases hh'
      funext v; unfold cmChildAtomInc inc' dropV1Inc
      simp [hne]
    have hmono_i : ∀ i : Fin k, (Mi' i).rank (setCompl BePlus) ≤ (Mi' i).rank (setCompl Be) := by
      intro i
      apply (Mi' i).rank_mono
      intro h' hh'
      dsimp only [setCompl, BePlus, setInsert] at hh' ⊢
      cases hB : Be h'
      · rfl
      · rw [hB, Bool.or_true] at hh'; cases hh'
    have hsum_le : sumFin k (fun i => (Mi' i).rank (setCompl BePlus)) ≤
        sumFin k (fun i => (Mi' i).rank (setCompl Be)) := sumFin_le hmono_i
    have hf_plus_ge := hf_ge BePlus
    have hf_plus_eq : f BePlus = setCard Be + 1 + sumFin k (fun i => (Mi' i).rank (setCompl BePlus)) := by
      unfold f; rw [hcard_plus, sumFin_congr hcongr_minus]
    have hsum_eq : sumFin k (fun i => (Mi' i).rank (setCompl BePlus)) =
        sumFin k (fun i => (Mi' i).rank (setCompl Be)) := by omega
    have hf_plus_exact : f (setInsert e Be) = k * (n - 1) := by
      change f BePlus = k * (n - 1); omega
    have hf'_Be_exact : setCard Be + sumFin k (fun i =>
        (loreaMatroid (cmChildAtomInc H0plusD E_col (dropV1Inc v1 e inc) i)).rank (setCompl Be)) + 1 =
        k * (n - 1) := by
      change setCard Be + sumFin k (fun i => (Mi' i).rank (setCompl Be)) + 1 = k * (n - 1); omega
    refine ⟨Be, hBee, hf_plus_exact, hf'_Be_exact, fun i => ?_⟩
    change (Mi' i).rank (setCompl BePlus) = (Mi' i).rank (setCompl Be)
    exact (by
      have hrec : ∀ {l : List (Fin k)} {g1 g2 : Fin k → Nat},
          (∀ j ∈ l, g1 j ≤ g2 j) →
          l.foldr (fun j acc => g1 j + acc) 0 = l.foldr (fun j acc => g2 j + acc) 0 →
          ∀ j ∈ l, g1 j = g2 j := by
        intro l g1 g2
        induction l with
        | nil => intro _ _ _ h; exact (nomatch h)
        | cons a ls ih =>
          intro hle heq j hj
          simp only [List.foldr_cons] at heq
          have ha := hle a (List.Mem.head _)
          have hls_le : ls.foldr (fun x acc => g1 x + acc) 0 ≤ ls.foldr (fun x acc => g2 x + acc) 0 := by
            have hr : ∀ l' : List (Fin k), (∀ x ∈ l', g1 x ≤ g2 x) →
                l'.foldr (fun x acc => g1 x + acc) 0 ≤ l'.foldr (fun x acc => g2 x + acc) 0 := by
              intro l'; induction l' with
              | nil => intro _; exact Nat.le_refl 0
              | cons b bs ihb =>
                intro hb; simp only [List.foldr_cons]
                have := hb b (List.Mem.head _); have := ihb (fun x hx => hb x (List.Mem.tail _ hx)); omega
            exact hr ls (fun x hx => hle x (List.Mem.tail _ hx))
          cases hj with
          | head => omega
          | tail _ hj' => exact ih (fun x hx => hle x (List.Mem.tail _ hx)) (by omega) j hj'
      exact hrec (fun j _ => hmono_i j) hsum_eq i (mem_finRange i))
  -- Part 1: R ⊆ Bmax
  have hR_sub_Bmax : setSub R Bmax := by
    intro e heR
    have ⟨Be, _, hfPlus, _, _⟩ := hdrop_wit e heR
    have hsub := hBmax_max (setInsert e Be) (hfPlus.trans hBmax_val.symm)
    exact hsub e (by unfold setInsert; rw [beq_self_eq_true]; rfl)
  -- Part 2: Exact partition representation `(Qi, Q)`
  let Qi : Fin k → Fin n → Fin n := fun i =>
    Classical.choose (lorea_rank_eq_min_partition (cmChildAtomInc H0plusD E_col inc i) Xmin)
  have hQi_spec : ∀ i : Fin k,
      n - numParts (Qi i) + eCross1 (cmChildAtomInc H0plusD E_col inc i) Xmin (Qi i) =
      (Mi i).rank Xmin := fun i =>
    Classical.choose_spec (lorea_rank_eq_min_partition (cmChildAtomInc H0plusD E_col inc i) Xmin)
  let Q := meetPart Qi
  let Bstar : Fin m → Bool := fun h =>
    (H0plusD h && crossesPart inc Q h) ||
    (List.finRange k).any (fun i => E_col i h && crossesPart inc (Qi i) h)
  have hBstar_iff : ∀ g : Fin m, Bstar g = true ↔
      ∃ i : Fin k, crossesPart (cmChildAtomInc H0plusD E_col inc i) (Qi i) g = true := by
    intro g
    have heq := childAtom_crossesAny_eq H0plusD E_col inc Qi g
    dsimp only [Bstar, Q]
    rw [← heq]
    unfold crossesAny
    rw [cm_list_any_eq_true]
    exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, mem_finRange i, hi⟩⟩
  have hBstar_sub_Bmax : setSub Bstar Bmax := by
    intro g hg
    cases hBg : Bmax g
    · exfalso
      have ⟨i0, hi0⟩ := (hBstar_iff g).mp hg
      have hXg : Xmin g = true := by unfold Xmin setCompl; rw [hBg]; rfl
      have hdrop_i0 : (Mi i0).rank (setCompl (setInsert g Bmax)) + 1 ≤ (Mi i0).rank Xmin := by
        have hle := lorea_rank_le_partition (cmChildAtomInc H0plusD E_col inc i0)
          (setCompl (setInsert g Bmax)) (Qi i0)
        change (Mi i0).rank (setCompl (setInsert g Bmax)) ≤
          n - numParts (Qi i0) + eCross1 (cmChildAtomInc H0plusD E_col inc i0) (setCompl (setInsert g Bmax)) (Qi i0) at hle
        have hcr_drop :
            eCross1 (cmChildAtomInc H0plusD E_col inc i0) (setCompl (setInsert g Bmax)) (Qi i0) + 1 =
            eCross1 (cmChildAtomInc H0plusD E_col inc i0) Xmin (Qi i0) := by
          unfold eCross1
          have hrem := countP_remove_one
            (fun h => Xmin h && crossesPart (cmChildAtomInc H0plusD E_col inc i0) (Qi i0) h)
            (noDup_finRange m) (mem_finRange g)
          have hcongr : (List.finRange m).countP
              (fun h => (h != g) && (Xmin h && crossesPart (cmChildAtomInc H0plusD E_col inc i0) (Qi i0) h)) =
              (List.finRange m).countP
              (fun h => setCompl (setInsert g Bmax) h && crossesPart (cmChildAtomInc H0plusD E_col inc i0) (Qi i0) h) := by
            apply countP_congr; intro h _
            dsimp only [Xmin, setCompl, setInsert, bne]
            cases (h == g) <;> cases Bmax h <;> cases crossesPart (cmChildAtomInc H0plusD E_col inc i0) (Qi i0) h <;> rfl
          rw [hcongr, hXg, hi0] at hrem
          unfold b2n at hrem; simp at hrem; exact hrem
        have hsp := hQi_spec i0
        omega
      have hmono_all : ∀ i : Fin k, (Mi i).rank (setCompl (setInsert g Bmax)) ≤ (Mi i).rank Xmin := by
        intro i
        apply (Mi i).rank_mono
        intro h hh
        dsimp only [Xmin, setCompl, setInsert] at hh ⊢
        cases hB : Bmax h
        · rfl
        · rw [hB, Bool.or_true] at hh; cases hh
      have hsum_drop : sumFin k (fun i => (Mi i).rank (setCompl (setInsert g Bmax))) + 1 ≤
          sumFin k (fun i => (Mi i).rank Xmin) := by
        have hrec : ∀ (cs : List (Fin k)), i0 ∈ cs →
            cs.foldr (fun i acc => (Mi i).rank (setCompl (setInsert g Bmax)) + acc) 0 + 1 ≤
            cs.foldr (fun i acc => (Mi i).rank Xmin + acc) 0 := by
          intro cs
          induction cs with
          | nil => intro h; exact (nomatch h)
          | cons c cs ih =>
            intro hmem
            simp only [List.foldr_cons]
            cases hmem with
            | head =>
              have hrest : cs.foldr (fun i acc => (Mi i).rank (setCompl (setInsert g Bmax)) + acc) 0 ≤
                  cs.foldr (fun i acc => (Mi i).rank Xmin + acc) 0 := by
                have hr : ∀ l' : List (Fin k),
                    l'.foldr (fun i acc => (Mi i).rank (setCompl (setInsert g Bmax)) + acc) 0 ≤
                    l'.foldr (fun i acc => (Mi i).rank Xmin + acc) 0 := by
                  intro l'; induction l' with
                  | nil => exact Nat.le_refl 0
                  | cons b bs ihb => simp only [List.foldr_cons]; have := hmono_all b; omega
                exact hr cs
              omega
            | tail _ htail =>
              have := hmono_all c; have := ih htail; omega
        exact hrec (List.finRange k) (mem_finRange i0)
      have hcard_ins := setCard_insert_of_false hBg
      have hf_ins : f (setInsert g Bmax) ≤ f Bmax := by
        unfold f; change _ ≤ setCard Bmax + sumFin k (fun i => (Mi i).rank Xmin); omega
      have hf_ins_eq : f (setInsert g Bmax) = f Bmax := by
        have := hf_ge (setInsert g Bmax); omega
      have hsub := hBmax_max (setInsert g Bmax) hf_ins_eq
      have hBt := hsub g (by unfold setInsert; rw [beq_self_eq_true]; rfl)
      rw [hBt] at hBg; cases hBg
    · rfl
  have hXmin_zero : ∀ i : Fin k, eCross1 (cmChildAtomInc H0plusD E_col inc i) Xmin (Qi i) = 0 := by
    intro i
    unfold eCross1
    apply countP_eq_zero_of_false; intro h
    cases hXh : Xmin h
    · rfl
    · cases hcr : crossesPart (cmChildAtomInc H0plusD E_col inc i) (Qi i) h
      · simp
      · exfalso
        have hBs : Bstar h = true := (hBstar_iff h).mpr ⟨i, hcr⟩
        have hBm := hBstar_sub_Bmax h hBs
        unfold Xmin setCompl at hXh; rw [hBm] at hXh; cases hXh
  have hMi_Xmin : ∀ i : Fin k, (Mi i).rank Xmin = n - numParts (Qi i) := by
    intro i; have h1 := hQi_spec i; rw [hXmin_zero i] at h1; omega
  have hBmax_sub_Bstar : setSub Bmax Bstar := by
    intro g hg
    cases hBs : Bstar g
    · exfalso
      have hncr : ∀ i : Fin k, crossesPart (cmChildAtomInc H0plusD E_col inc i) (Qi i) g = false := by
        intro i
        cases hc : crossesPart (cmChildAtomInc H0plusD E_col inc i) (Qi i) g
        · rfl
        · have ht := (hBstar_iff g).mpr ⟨i, hc⟩; rw [ht] at hBs; cases hBs
      have hle_i : ∀ i : Fin k, (Mi i).rank (setCompl (setErase g Bmax)) ≤ (Mi i).rank Xmin := by
        intro i
        have h1 := lorea_rank_le_partition (cmChildAtomInc H0plusD E_col inc i)
          (setCompl (setErase g Bmax)) (Qi i)
        change (Mi i).rank (setCompl (setErase g Bmax)) ≤
          n - numParts (Qi i) + eCross1 (cmChildAtomInc H0plusD E_col inc i) (setCompl (setErase g Bmax)) (Qi i) at h1
        have h0 : eCross1 (cmChildAtomInc H0plusD E_col inc i) (setCompl (setErase g Bmax)) (Qi i) = 0 := by
          unfold eCross1
          apply countP_eq_zero_of_false; intro h
          cases decEq h g with
          | isTrue heq => rw [heq, hncr i, Bool.and_false]
          | isFalse hne =>
            cases hBm : Bmax h
            · cases hcr : crossesPart (cmChildAtomInc H0plusD E_col inc i) (Qi i) h
              · simp
              · exfalso
                have hBm' := hBstar_sub_Bmax h ((hBstar_iff h).mpr ⟨i, hcr⟩)
                rw [hBm'] at hBm; cases hBm
            · have hcf : setCompl (setErase g Bmax) h = false := by
                unfold setCompl setErase
                have hbeq : (h == g) = false := by
                  cases hb : (h == g) with
                  | false => rfl
                  | true => exact absurd (beq_iff_eq.mp hb) hne
                rw [hbeq, hBm]; rfl
              rw [hcf]; rfl
        rw [h0, ← hMi_Xmin i] at h1; omega
      have hsum_le := sumFin_le hle_i
      have herase := setCard_erase_add g Bmax
      rw [hg] at herase; unfold b2n at herase; simp at herase
      have hge := hf_ge (setErase g Bmax)
      have hf_er : f (setErase g Bmax) = setCard (setErase g Bmax) +
          sumFin k (fun i => (Mi i).rank (setCompl (setErase g Bmax))) := rfl
      have hf_bm : f Bmax = setCard Bmax + sumFin k (fun i => (Mi i).rank Xmin) := rfl
      omega
    · rfl
  have hBmax_iff : ∀ h, Bmax h = true ↔
      (H0plusD h = true ∧ crossesPart inc Q h = true) ∨
      ∃ i : Fin k, E_col i h = true ∧ crossesPart inc (Qi i) h = true := by
    intro h
    constructor
    · intro hBm
      have hBs := hBmax_sub_Bstar h hBm
      unfold Bstar at hBs
      cases Bool.or_eq_true_iff.mp hBs with
      | inl h1 => exact Or.inl (Bool.and_eq_true_iff.mp h1)
      | inr h2 =>
        have ⟨i, _, hi⟩ := (cm_list_any_eq_true _ _).mp h2
        exact Or.inr ⟨i, Bool.and_eq_true_iff.mp hi⟩
    · intro hor
      apply hBstar_sub_Bmax h
      unfold Bstar
      cases hor with
      | inl h1 => rw [Bool.and_eq_true_iff.mpr h1]; rfl
      | inr h2 =>
        have ⟨i, hE, hcr⟩ := h2
        have hany := (cm_list_any_eq_true (fun j => E_col j h && crossesPart inc (Qi j) h) (List.finRange k)).mpr
          ⟨i, mem_finRange i, Bool.and_eq_true_iff.mpr ⟨hE, hcr⟩⟩
        rw [hany, Bool.or_true]
  have hBmax_card : setCard Bmax = sumFin k (fun i => numParts (Qi i) - 1) := by
    have hf_eq : setCard Bmax + sumFin k (fun i => n - numParts (Qi i)) = k * (n - 1) := by
      have : f Bmax = setCard Bmax + sumFin k (fun i => (Mi i).rank Xmin) := rfl
      rw [sumFin_congr hMi_Xmin] at this
      omega
    have hcomp := cm_sumFin_sub_complement (by omega : 0 < n) Qi
    omega
  have hBmax_split : setCard Bmax =
      eCross1 inc H0plusD Q + sumFin k (fun i => eCross1 inc (E_col i) (Qi i)) := by
    rw [← childAtom_eCross_eq H0plusD E_col hdisj_H hdisj_E inc Qi]
    unfold setCard eCross
    apply countP_congr; intro h _
    unfold setUniv; rw [Bool.true_and, childAtom_crossesAny_eq H0plusD E_col inc Qi h]
    change Bmax h = Bstar h
    cases hBm : Bmax h <;> cases hBs : Bstar h
    · rfl
    · exfalso; have := hBstar_sub_Bmax h hBs; rw [this] at hBm; cases hBm
    · exfalso; have := hBmax_sub_Bstar h hBm; rw [this] at hBs; cases hBs
    · rfl
  -- Part 3: q = 2 bound
  have hPart3 : numParts Q = 2 → setCard R ≤ eCross1 inc H0plusD Q ∧ eCross1 inc H0plusD Q ≤ k := by
    intro hq2
    have hR_le_ec : setCard R ≤ eCross1 inc H0plusD Q := by
      unfold setCard eCross1
      apply countP_le_of_imp
      intro h hh
      have hH := (hR_sub h hh).1
      have hBm := hR_sub_Bmax h hh
      cases (hBmax_iff h).mp hBm with
      | inl h1 => exact Bool.and_eq_true_iff.mpr h1
      | inr h2 =>
        have ⟨i, hEi, _⟩ := h2
        rw [hdisj_H i h hH] at hEi; cases hEi
    have hec_le_Bmax : eCross1 inc H0plusD Q ≤ setCard Bmax := by
      unfold eCross1 setCard
      apply countP_le_of_imp
      intro h hh
      exact (hBmax_iff h).mpr (Or.inl (Bool.and_eq_true_iff.mp hh))
    have hBmax_le_k : setCard Bmax ≤ k := by
      rw [hBmax_card]
      have h1 : sumFin k (fun i => numParts (Qi i) - 1) ≤ sumFin k (fun _ => 1) := by
        apply sumFin_le; intro i
        have hle : numParts (Qi i) ≤ numParts Q := numParts_le_meetPart Qi i
        omega
      rw [cm_sumFin_const, Nat.mul_one] at h1
      exact h1
    omega
  -- Part 4: q = 3 3-part edge dichotomy
  have hPart4 : numParts Q = 3 →
      (∃ e, R e = true ∧
        ∃ x y : Fin n, inc e x = true ∧ inc e y = true ∧
          Q v1 ≠ Q x ∧ Q v1 ≠ Q y ∧ Q x ≠ Q y) →
      setCard R ≤ k := by
    intro hq3 ⟨e, heR, x, y, hincx, hincy, hQvx, hQvy, hQxy⟩
    have ⟨hHe, hincv1, hcard_e, _⟩ := hR_sub e heR
    have hvx : v1 ≠ x := fun h => hQvx (congrArg Q h)
    have hvy : v1 ≠ y := fun h => hQvy (congrArg Q h)
    have hxy : x ≠ y := fun h => hQxy (congrArg Q h)
    have he_exhaust : ∀ z : Fin n, inc e z = true → z = v1 ∨ z = x ∨ z = y :=
      setCard_three_exhaust hcard_e hvx hvy hxy hincv1 hincx hincy
    have ⟨Be, hBee, _, hf'Be, hMi'_eq⟩ := hdrop_wit e heR
    let inc' := dropV1Inc v1 e inc
    let Mi' : Fin k → Matroid m := fun i => loreaMatroid (cmChildAtomInc H0plusD E_col inc' i)
    let Xe : Fin m → Bool := setCompl Be
    let BePlus : Fin m → Bool := setInsert e Be
    let XeMinus : Fin m → Bool := setCompl BePlus
    change setCard Be + sumFin k (fun i => (Mi' i).rank Xe) + 1 = k * (n - 1) at hf'Be
    let Ri : Fin k → Fin n → Fin n := fun i =>
      Classical.choose (lorea_rank_eq_min_partition (cmChildAtomInc H0plusD E_col inc' i) Xe)
    have hRi_spec : ∀ i : Fin k,
        n - numParts (Ri i) + eCross1 (cmChildAtomInc H0plusD E_col inc' i) Xe (Ri i) =
        (Mi' i).rank Xe := fun i =>
      Classical.choose_spec (lorea_rank_eq_min_partition (cmChildAtomInc H0plusD E_col inc' i) Xe)
    let Rp := meetPart Ri
    let BR : Fin m → Bool := fun h =>
      (H0plusD h && crossesPart inc Rp h) ||
      (List.finRange k).any (fun i => E_col i h && crossesPart inc (Ri i) h)
    have hBR_iff : ∀ g : Fin m, BR g = true ↔
        ∃ i : Fin k, crossesPart (cmChildAtomInc H0plusD E_col inc i) (Ri i) g = true := by
      intro g
      have heq := childAtom_crossesAny_eq H0plusD E_col inc Ri g
      dsimp only [BR, Rp]
      rw [← heq]; unfold crossesAny; rw [cm_list_any_eq_true]
      exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, mem_finRange i, hi⟩⟩
    -- 4a: `x` and `y` lie in the same part of every `Ri i` (hence of `Rp`)
    have hRixy : ∀ i : Fin k, Ri i x = Ri i y := by
      intro i
      cases decEq (Ri i x) (Ri i y) with
      | isTrue heq => exact heq
      | isFalse hne =>
        exfalso
        have he_cr' : crossesPart (cmChildAtomInc H0plusD E_col inc' i) (Ri i) e = true := by
          apply (cm_crossesPart_iff _ _ _).mpr
          refine ⟨x, y, ?_, ?_, hne⟩
          · unfold cmChildAtomInc inc' dropV1Inc
            have hxne : ¬ (x = v1) := fun h => hvx h.symm
            simp [hHe, hxne, hincx]
          · unfold cmChildAtomInc inc' dropV1Inc
            have hyne : ¬ (y = v1) := fun h => hvy h.symm
            simp [hHe, hyne, hincy]
        have hXe_e : Xe e = true := by unfold Xe setCompl; rw [hBee]; rfl
        have hrem := countP_remove_one
          (fun h => Xe h && crossesPart (cmChildAtomInc H0plusD E_col inc' i) (Ri i) h)
          (noDup_finRange m) (mem_finRange e)
        have hcongr : (List.finRange m).countP
            (fun h => (h != e) && (Xe h && crossesPart (cmChildAtomInc H0plusD E_col inc' i) (Ri i) h)) =
            (List.finRange m).countP
            (fun h => XeMinus h && crossesPart (cmChildAtomInc H0plusD E_col inc' i) (Ri i) h) := by
          apply countP_congr; intro h _
          unfold Xe XeMinus BePlus setCompl setInsert bne
          cases (h == e) <;> cases Be h <;> cases crossesPart (cmChildAtomInc H0plusD E_col inc' i) (Ri i) h <;> rfl
        rw [hcongr, hXe_e, he_cr'] at hrem
        unfold b2n at hrem; simp at hrem
        have hle := lorea_rank_le_partition (cmChildAtomInc H0plusD E_col inc' i) XeMinus (Ri i)
        change (Mi' i).rank XeMinus ≤
          n - numParts (Ri i) + eCross1 (cmChildAtomInc H0plusD E_col inc' i) XeMinus (Ri i) at hle
        have hsp := hRi_spec i
        have heq_rk : (Mi' i).rank XeMinus = (Mi' i).rank Xe := hMi'_eq i
        unfold eCross1 at hle hsp
        omega
    have hRpxy : Rp x = Rp y := (meetPart_eq_iff Ri x y).mpr hRixy
    have he_not_cr' : ∀ i : Fin k, crossesPart (cmChildAtomInc H0plusD E_col inc' i) (Ri i) e = false := by
      intro i
      cases hc : crossesPart (cmChildAtomInc H0plusD E_col inc' i) (Ri i) e
      · rfl
      · exfalso
        have ⟨u, v, hu, hv, hne⟩ := (cm_crossesPart_iff _ _ _).mp hc
        unfold cmChildAtomInc inc' dropV1Inc at hu hv
        have hu_v : u ≠ v1 ∧ inc e u = true := by
          cases huv1 : (u == v1)
          · have h1 : u ≠ v1 := fun h => by rw [beq_iff_eq.mpr h] at huv1; cases huv1
            simp [h1] at hu; exact ⟨h1, hu.2⟩
          · have h1 := beq_iff_eq.mp huv1; simp [h1] at hu
        have hv_v : v ≠ v1 ∧ inc e v = true := by
          cases hvv1 : (v == v1)
          · have h1 : v ≠ v1 := fun h => by rw [beq_iff_eq.mpr h] at hvv1; cases hvv1
            simp [h1] at hv; exact ⟨h1, hv.2⟩
          · have h1 := beq_iff_eq.mp hvv1; simp [h1] at hv
        have hu_xy : u = x ∨ u = y := by
          cases he_exhaust u hu_v.2 with | inl h => exact absurd h hu_v.1 | inr h => exact h
        have hv_xy : v = x ∨ v = y := by
          cases he_exhaust v hv_v.2 with | inl h => exact absurd h hv_v.1 | inr h => exact h
        cases hu_xy with
        | inl hux =>
          subst hux
          cases hv_xy with
          | inl hvx' => subst hvx'; exact hne rfl
          | inr hvy' => subst hvy'; exact hne (hRixy i)
        | inr huy =>
          subst huy
          cases hv_xy with
          | inl hvx' => subst hvx'; exact hne (hRixy i).symm
          | inr hvy' => subst hvy'; exact hne rfl
    have heCross_XeMinus : ∀ i : Fin k,
        eCross1 (cmChildAtomInc H0plusD E_col inc i) XeMinus (Ri i) =
        eCross1 (cmChildAtomInc H0plusD E_col inc' i) Xe (Ri i) := by
      intro i
      unfold eCross1
      apply countP_congr; intro h _
      cases decEq h e with
      | isTrue heq =>
        rw [heq]
        have hXm : XeMinus e = false := by
          unfold XeMinus BePlus setCompl setInsert; rw [beq_self_eq_true]; rfl
        rw [hXm, he_not_cr' i, Bool.false_and, Bool.and_false]
      | isFalse hne =>
        have hXeq : XeMinus h = Xe h := by
          unfold XeMinus Xe BePlus setCompl setInsert
          have hbeq : (h == e) = false := by
            cases hb : (h == e) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp hb) hne
          rw [hbeq]; rfl
        have hceq : crossesPart (cmChildAtomInc H0plusD E_col inc i) (Ri i) h =
            crossesPart (cmChildAtomInc H0plusD E_col inc' i) (Ri i) h := by
          have hinc_eq : cmChildAtomInc H0plusD E_col inc i h = cmChildAtomInc H0plusD E_col inc' i h := by
            funext v; unfold cmChildAtomInc inc' dropV1Inc; simp [hne]
          unfold crossesPart; rw [hinc_eq]
        rw [hXeq, hceq]
    -- 4b: `BR` is tight: `f BR = k * (n - 1)` and `setCard BR = sumFin k (fun i => numParts (Ri i) - 1)`
    have hBR_le_card : setCard BR ≤
        setCard BePlus + sumFin k (fun i => eCross1 (cmChildAtomInc H0plusD E_col inc i) XeMinus (Ri i)) := by
      have hdiff := setCard_add_diff BR BePlus
      have hinter_le : setCard (setInter BR BePlus) ≤ setCard BePlus :=
        setCard_le (fun _ h => (Bool.and_eq_true_iff.mp h).2)
      have hdiff_le : setCard (setDiff BR BePlus) ≤
          sumFin k (fun i => eCross1 (cmChildAtomInc H0plusD E_col inc i) XeMinus (Ri i)) := by
        have hcongr : setCard (setDiff BR BePlus) =
            (List.finRange m).countP (fun h =>
              (List.finRange k).any (fun i =>
                XeMinus h && crossesPart (cmChildAtomInc H0plusD E_col inc i) (Ri i) h)) := by
          unfold setCard
          apply countP_congr; intro h _
          cases h1 : setDiff BR BePlus h <;>
          cases h2 : (List.finRange k).any (fun i =>
            XeMinus h && crossesPart (cmChildAtomInc H0plusD E_col inc i) (Ri i) h)
          · rfl
          · exfalso
            have ⟨i, _, hi⟩ := (cm_list_any_eq_true _ _).mp h2
            have ⟨hXm, hcr⟩ := Bool.and_eq_true_iff.mp hi
            have hBRh := (hBR_iff h).mpr ⟨i, hcr⟩
            unfold setDiff at h1; unfold XeMinus setCompl at hXm
            rw [hBRh, hXm] at h1; cases h1
          · exfalso
            unfold setDiff at h1
            have ⟨hBRh, hnotBp⟩ := Bool.and_eq_true_iff.mp h1
            have ⟨i, hcr⟩ := (hBR_iff h).mp hBRh
            have ht := (cm_list_any_eq_true
              (fun j => XeMinus h && crossesPart (cmChildAtomInc H0plusD E_col inc j) (Ri j) h)
              (List.finRange k)).mpr
              ⟨i, mem_finRange i, Bool.and_eq_true_iff.mpr ⟨hnotBp, hcr⟩⟩
            rw [ht] at h2; cases h2
          · rfl
        rw [hcongr]
        exact cm_countP_any_le_sumFin
          (fun i h => XeMinus h && crossesPart (cmChildAtomInc H0plusD E_col inc i) (Ri i) h)
      omega
    have hMi_BR_le : ∀ i : Fin k, (Mi i).rank (setCompl BR) ≤ n - numParts (Ri i) := by
      intro i
      have h1 := lorea_rank_le_partition (cmChildAtomInc H0plusD E_col inc i) (setCompl BR) (Ri i)
      change (Mi i).rank (setCompl BR) ≤
        n - numParts (Ri i) + eCross1 (cmChildAtomInc H0plusD E_col inc i) (setCompl BR) (Ri i) at h1
      have h0 : eCross1 (cmChildAtomInc H0plusD E_col inc i) (setCompl BR) (Ri i) = 0 := by
        unfold eCross1
        apply countP_eq_zero_of_false; intro h
        cases hcr : crossesPart (cmChildAtomInc H0plusD E_col inc i) (Ri i) h
        · simp
        · have hBRh := (hBR_iff h).mpr ⟨i, hcr⟩
          unfold setCompl; rw [hBRh]; rfl
      rw [h0] at h1; omega
    have hcard_BePlus : setCard BePlus = setCard Be + 1 := setCard_insert_of_false hBee
    have hsum_Ri_eq : sumFin k (fun i => n - numParts (Ri i)) +
        sumFin k (fun i => eCross1 (cmChildAtomInc H0plusD E_col inc i) XeMinus (Ri i)) =
        sumFin k (fun i => (Mi' i).rank Xe) := by
      rw [← sumFin_add]
      exact sumFin_congr (fun i => by rw [heCross_XeMinus i]; exact hRi_spec i)
    have hf_BR_eq : f BR = k * (n - 1) := by
      have hge := hf_ge BR
      have hsum_le := sumFin_le hMi_BR_le
      unfold f at hge ⊢
      omega
    have hBR_card : setCard BR = sumFin k (fun i => numParts (Ri i) - 1) := by
      have hge := hf_ge BR
      have hsum_le := sumFin_le hMi_BR_le
      have hcomp := cm_sumFin_sub_complement (by omega : 0 < n) Ri
      unfold f at hge
      omega
    -- 4c: `Q` refines `Rp`
    have hBR_sub_Bmax : setSub BR Bmax := hBmax_max BR (hf_BR_eq.trans hBmax_val.symm)
    have hQ_ref_Rp : ∀ a b : Fin n, Q a = Q b → Rp a = Rp b := by
      intro a b hQab
      apply (meetPart_eq_iff Ri a b).mpr
      intro i
      let pairP : Fin 2 → Fin n → Fin n := fun j => if j.val = 0 then Qi i else Ri i
      let QRi := meetPart pairP
      have hQR_zero : eCross1 (cmChildAtomInc H0plusD E_col inc i) Xmin QRi = 0 := by
        unfold eCross1
        apply countP_eq_zero_of_false; intro h
        cases hXh : Xmin h
        · rfl
        · cases hcr : crossesPart (cmChildAtomInc H0plusD E_col inc i) QRi h
          · simp
          · exfalso
            have ⟨j, hj⟩ := (crossesPart_meetPart_iff (cmChildAtomInc H0plusD E_col inc i) pairP h).mp hcr
            have hBm : Bmax h = true := by
              cases hjv : j.val with
              | zero =>
                have hp0 : pairP j = Qi i := by unfold pairP; simp [hjv]
                rw [hp0] at hj
                exact hBstar_sub_Bmax h ((hBstar_iff h).mpr ⟨i, hj⟩)
              | succ _ =>
                have hp1 : pairP j = Ri i := by unfold pairP; simp [hjv]
                rw [hp1] at hj
                exact hBR_sub_Bmax h ((hBR_iff h).mpr ⟨i, hj⟩)
            unfold Xmin setCompl at hXh; rw [hBm] at hXh; cases hXh
      have hle_QR := lorea_rank_le_partition (cmChildAtomInc H0plusD E_col inc i) Xmin QRi
      change (Mi i).rank Xmin ≤
        n - numParts QRi + eCross1 (cmChildAtomInc H0plusD E_col inc i) Xmin QRi at hle_QR
      rw [hQR_zero, hMi_Xmin i] at hle_QR
      have hQi_le_QR : numParts (Qi i) ≤ numParts QRi := by
        have h0 := numParts_le_meetPart pairP ⟨0, by omega⟩
        have hp0 : pairP ⟨0, by omega⟩ = Qi i := rfl
        rw [hp0] at h0; exact h0
      have hnp_le := cm_numParts_le QRi
      have hnp_eq : numParts (Qi i) = numParts QRi := by omega
      have href0 : ∀ u v, QRi u = QRi v → Qi i u = Qi i v := fun u v huv =>
        (meetPart_eq_iff pairP u v).mp huv ⟨0, by omega⟩
      have hQab_i : Qi i a = Qi i b := (meetPart_eq_iff Qi a b).mp hQab i
      have hQR_ab : QRi a = QRi b := (coarsens_eq_of_numParts_eq href0 hnp_eq a b).mp hQab_i
      have h1 := (meetPart_eq_iff pairP a b).mp hQR_ab ⟨1, by omega⟩
      exact h1
    -- 4d: `v1` is separated from `x` in `Rp`
    have hRp_vx : Rp v1 ≠ Rp x := by
      have hfBe_ge : k * (n - 1) ≤ setCard Be + sumFin k (fun i => (Mi i).rank Xe) := hf_ge Be
      have hlt_sum : sumFin k (fun i => (Mi' i).rank Xe) < sumFin k (fun i => (Mi i).rank Xe) := by
        omega
      have ⟨i0, hi0_lt⟩ : ∃ i0 : Fin k, (Mi' i0).rank Xe < (Mi i0).rank Xe := by
        cases Classical.em (∃ i0 : Fin k, (Mi' i0).rank Xe < (Mi i0).rank Xe) with
        | inl h => exact h
        | inr hno =>
          exfalso
          have hge_all : ∀ i : Fin k, (Mi i).rank Xe ≤ (Mi' i).rank Xe := by
            intro i
            cases Nat.lt_or_ge ((Mi' i).rank Xe) ((Mi i).rank Xe) with
            | inl h => exact absurd ⟨i, h⟩ hno
            | inr h => exact h
          have := sumFin_le hge_all; omega
      intro hRp_eq
      have hRi_vx : Ri i0 v1 = Ri i0 x := (meetPart_eq_iff Ri v1 x).mp hRp_eq i0
      have hRi_vy : Ri i0 v1 = Ri i0 y := hRi_vx.trans (hRixy i0)
      have he_ncr : crossesPart (cmChildAtomInc H0plusD E_col inc i0) (Ri i0) e = false := by
        cases hc : crossesPart (cmChildAtomInc H0plusD E_col inc i0) (Ri i0) e
        · rfl
        · exfalso
          have ⟨u, v, hu, hv, hne⟩ := (cm_crossesPart_iff _ _ _).mp hc
          unfold cmChildAtomInc at hu hv
          have hu' := (Bool.and_eq_true_iff.mp hu).2
          have hv' := (Bool.and_eq_true_iff.mp hv).2
          have hru : Ri i0 u = Ri i0 v1 := by
            cases he_exhaust u hu' with
            | inl h1 => rw [h1]
            | inr h2 => cases h2 with | inl h2a => rw [h2a, hRi_vx] | inr h2b => rw [h2b, hRi_vy]
          have hrv : Ri i0 v = Ri i0 v1 := by
            cases he_exhaust v hv' with
            | inl h1 => rw [h1]
            | inr h2 => cases h2 with | inl h2a => rw [h2a, hRi_vx] | inr h2b => rw [h2b, hRi_vy]
          exact hne (hru.trans hrv.symm)
      have hcr_eq : eCross1 (cmChildAtomInc H0plusD E_col inc i0) Xe (Ri i0) =
          eCross1 (cmChildAtomInc H0plusD E_col inc' i0) Xe (Ri i0) := by
        unfold eCross1
        apply countP_congr; intro h _
        cases decEq h e with
        | isTrue heq => rw [heq, he_ncr, he_not_cr' i0, Bool.and_false]
        | isFalse hne =>
          have hinc_eq : cmChildAtomInc H0plusD E_col inc i0 h =
              cmChildAtomInc H0plusD E_col inc' i0 h := by
            funext v; unfold cmChildAtomInc inc' dropV1Inc; simp [hne]
          unfold crossesPart; rw [hinc_eq]
      have hle_i0 := lorea_rank_le_partition (cmChildAtomInc H0plusD E_col inc i0) Xe (Ri i0)
      change (Mi i0).rank Xe ≤
        n - numParts (Ri i0) + eCross1 (cmChildAtomInc H0plusD E_col inc i0) Xe (Ri i0) at hle_i0
      rw [hcr_eq, hRi_spec i0] at hle_i0
      omega
    -- 4e: `numParts Rp ≤ 2`, `R ⊆ BR`, hence `setCard R ≤ k`
    have hQ_exhaust := numParts_three_exhaust hq3 hQvx hQvy hQxy
    have hRp_two : ∀ z : Fin n, Rp z = Rp v1 ∨ Rp z = Rp x := by
      intro z
      cases hQ_exhaust z with
      | inl h1 => exact Or.inl (hQ_ref_Rp z v1 h1)
      | inr h2 =>
        cases h2 with
        | inl h2a => exact Or.inr (hQ_ref_Rp z x h2a)
        | inr h2b => exact Or.inr ((hQ_ref_Rp z y h2b).trans hRpxy.symm)
    have hRp_np : numParts Rp ≤ 2 := numParts_le_two_of_two_vals (Rp v1) (Rp x) hRp_two
    have hR_sub_BR : setSub R BR := by
      intro g hg
      have ⟨hHg, hgv1, _, _⟩ := hR_sub g hg
      have hBm := hR_sub_Bmax g hg
      have hgQ : crossesPart inc Q g = true := by
        cases (hBmax_iff g).mp hBm with
        | inl h1 => exact h1.2
        | inr h2 =>
          have ⟨i, hEi, _⟩ := h2
          rw [hdisj_H i g hHg] at hEi; cases hEi
      have ⟨u, v, hu, hv, hneQ⟩ := (cm_crossesPart_iff inc Q g).mp hgQ
      have ⟨w, hw_inc, hw_neQ⟩ : ∃ w : Fin n, inc g w = true ∧ Q w ≠ Q v1 := by
        cases decEq (Q u) (Q v1) with
        | isTrue hu1 => exact ⟨v, hv, fun hv1 => hneQ (hu1.trans hv1.symm)⟩
        | isFalse hu1 => exact ⟨u, hu, hu1⟩
      have hw_Rp : Rp w = Rp x := by
        cases hQ_exhaust w with
        | inl h1 => exact absurd h1 hw_neQ
        | inr h2 =>
          cases h2 with
          | inl h2a => exact hQ_ref_Rp w x h2a
          | inr h2b => exact (hQ_ref_Rp w y h2b).trans hRpxy.symm
      have hgRp : crossesPart inc Rp g = true :=
        (cm_crossesPart_iff inc Rp g).mpr ⟨v1, w, hgv1, hw_inc, fun h => hRp_vx (h.trans hw_Rp)⟩
      unfold BR; rw [hHg, hgRp]; rfl
    have hBR_le_k : setCard BR ≤ k := by
      rw [hBR_card]
      have h1 : sumFin k (fun i => numParts (Ri i) - 1) ≤ sumFin k (fun _ => 1) := by
        apply sumFin_le; intro i
        have hle : numParts (Ri i) ≤ numParts Rp := numParts_le_meetPart Ri i
        omega
      rw [cm_sumFin_const, Nat.mul_one] at h1
      exact h1
    have hR_le_BR : setCard R ≤ setCard BR := setCard_le hR_sub_BR
    omega
  exact ⟨Bmax, Qi, hR_sub_Bmax, hBmax_iff, hBmax_card, hBmax_split, hPart3, hPart4⟩

end Kriesell
