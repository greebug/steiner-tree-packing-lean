/-
  Kriesell/AtomGluing.lean (Draft Prototype: work/WS2_AtomGluing_Proto.lean)
  Balanced Eulerian orientation, Case 1 root-atom lifting, 3-port (`n' = 2`, Lemma 3.4)
  child-atom solver, Lemma 3.7 Eulerian gluing bridge, unified single-shore splicing,
  and master inductive packing theorem for Claims B and C (`k ≥ 3`).

  Pure Lean 4.37.0 core (`import Kriesell.AtomDecomp` only):
  ZERO Mathlib imports, ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`.
-/

import Kriesell.AtomDecomp

namespace Kriesell

open KriesellPilot

/-! ## 0. Private Combinatorial, `listSum`, Injection-Counting, and Pair-Extraction Utilities -/

private theorem ag_listSum_congr {α : Type u} {f g : α → Nat} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → listSum l f = listSum l g
  | [], _ => rfl
  | a :: t, h => by
    simp only [listSum]
    rw [h a (List.Mem.head _), ag_listSum_congr t (fun b hb => h b (List.Mem.tail _ hb))]

private theorem ag_listSum_add {α : Type u} (f g : α → Nat) :
    ∀ l : List α, listSum l (fun a => f a + g a) = listSum l f + listSum l g
  | [] => rfl
  | a :: t => by
    have ih := ag_listSum_add f g t
    simp only [listSum]
    omega

private theorem ag_listSum_le {α : Type u} {f g : α → Nat} :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → listSum l f ≤ listSum l g
  | [], _ => Nat.le_refl 0
  | a :: t, h => by
    have ha := h a (List.Mem.head _)
    have ht := ag_listSum_le t (fun b hb => h b (List.Mem.tail _ hb))
    simp only [listSum]
    omega

private theorem ag_listSum_zero {α : Type u} :
    ∀ l : List α, listSum l (fun _ => 0) = 0
  | [] => rfl
  | _ :: t => by simp [listSum, ag_listSum_zero t]

private theorem ag_listSum_b2n {α : Type u} (p : α → Bool) :
    ∀ l : List α, listSum l (fun a => b2n (p a)) = l.countP p
  | [] => rfl
  | a :: t => by
    rw [countP_cons_b2n]
    simp only [listSum]
    rw [ag_listSum_b2n p t]

private theorem ag_listSum_map {α : Type u} {β : Type v} (g : α → β) (f : β → Nat) :
    ∀ l : List α, listSum (l.map g) f = listSum l (fun a => f (g a))
  | [] => rfl
  | a :: t => by
    simp only [List.map_cons, listSum]
    rw [ag_listSum_map g f t]

private theorem ag_listSum_append {α : Type u} (f : α → Nat) :
    ∀ l1 l2 : List α, listSum (l1 ++ l2) f = listSum l1 f + listSum l2 f
  | [], l2 => by simp [listSum]
  | a :: t, l2 => by
    have ih := ag_listSum_append f t l2
    simp only [List.cons_append, listSum]
    omega

private theorem ag_countP_append {α : Type u} (p : α → Bool) (l1 l2 : List α) :
    (l1 ++ l2).countP p = l1.countP p + l2.countP p := by
  rw [← ag_listSum_b2n, ← ag_listSum_b2n, ← ag_listSum_b2n]
  exact ag_listSum_append (fun a => b2n (p a)) l1 l2

private theorem ag_countP_or_disj {α : Type u} (p q : α → Bool)
    (hdisj : ∀ a, p a = true → q a = false) :
    ∀ l : List α, l.countP (fun a => p a || q a) = l.countP p + l.countP q
  | [] => rfl
  | a :: t => by
    have ih := ag_countP_or_disj p q hdisj t
    rw [countP_cons_b2n, countP_cons_b2n, countP_cons_b2n]
    cases hp : p a
    · simp [b2n, ih]; omega
    · have hq := hdisj a hp
      simp [b2n, hq, ih]; omega

private theorem ag_countP_or3_disj {α : Type u} (p q r : α → Bool)
    (hpq : ∀ a, p a = true → q a = false)
    (hpr : ∀ a, p a = true → r a = false)
    (hqr : ∀ a, q a = true → r a = false)
    (l : List α) :
    l.countP (fun a => (p a || q a) || r a) = l.countP p + l.countP q + l.countP r := by
  rw [ag_countP_or_disj (fun a => p a || q a) r (fun a h => by
    cases Bool.or_eq_true_iff.mp h with
    | inl hp => exact hpr a hp
    | inr hq => exact hqr a hq)]
  rw [ag_countP_or_disj p q hpq]

private theorem ag_noDup_append {α : Type u} :
    ∀ {l1 l2 : List α}, NoDup l1 → NoDup l2 → (∀ x, x ∈ l1 → x ∉ l2) → NoDup (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: t, l2, .cons hnot h1, h2, hdisj =>
    .cons (fun hm => by
      cases List.mem_append.mp hm with
      | inl ht => exact hnot ht
      | inr h2m => exact hdisj a (List.Mem.head _) h2m)
      (ag_noDup_append h1 h2 (fun x hx => hdisj x (List.Mem.tail _ hx)))

private theorem ag_noDup_activeAtomEdges {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool) :
    NoDup (activeAtomEdges G S A) := by
  unfold activeAtomEdges
  apply ag_noDup_append
  · exact noDup_map_of_inj (fun _ _ h => Sum.inl.inj h) (noDup_filter _ (noDup_finRange m))
  · exact noDup_map_of_inj (fun _ _ h => Sum.inr.inj h) (noDup_filter _ (noDup_finRange n))
  · intro x hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨_, _, h⟩
    cases h

/-- Injection-based counting bound: if `f` maps `{a ∈ l1 | p a}` injectively into `{b ∈ l2 | q b}`
and `l1` has `NoDup`, then `l1.countP p ≤ l2.countP q`. -/
private theorem ag_countP_le_of_inj {α : Type u} {β : Type v} [BEq β] [LawfulBEq β]
    (l1 : List α) (l2 : List β) (p : α → Bool) (q : β → Bool) (f : α → β)
    (hnd1 : NoDup l1)
    (hmem : ∀ a ∈ l1, p a = true → f a ∈ l2 ∧ q (f a) = true)
    (hinj : ∀ a1 ∈ l1, ∀ a2 ∈ l1, p a1 = true → p a2 = true → f a1 = f a2 → a1 = a2) :
    l1.countP p ≤ l2.countP q :=
  countP_le_of_inj_map l1 l2 p q f hnd1
    (fun a ha hp => (hmem a ha hp).1) (fun a ha hp => (hmem a ha hp).2) hinj

/-- Computable undirected link predicate matching `Multigraph.isLink`. -/
private def isLinkBool {n m : Nat} (G : Multigraph n m) (e : Fin m) (x y : Fin n) : Bool :=
  ((G.u e == x) && (G.v e == y)) || ((G.u e == y) && (G.v e == x))

private theorem isLinkBool_iff {n m : Nat} (G : Multigraph n m) (e : Fin m) (x y : Fin n) :
    isLinkBool G e x y = true ↔ G.isLink e x y := by
  unfold isLinkBool Multigraph.isLink
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

private theorem isLinkBool_symm {n m : Nat} (G : Multigraph n m) (e : Fin m) (x y : Fin n) :
    isLinkBool G e x y = isLinkBool G e y x := by
  unfold isLinkBool
  cases (G.u e == x) <;> cases (G.v e == y) <;> cases (G.u e == y) <;> cases (G.v e == x) <;> rfl

/-- Self-contained list search avoiding version-sensitive `List.find?` lemmas. -/
private def findPred {α : Type} (p : α → Bool) : List α → Option α
  | [] => none
  | a :: l => if p a then some a else findPred p l

private theorem findPred_some {α : Type} {p : α → Bool} {l : List α} {a : α}
    (h : findPred p l = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [findPred] at h
  | cons b t ih =>
    unfold findPred at h
    cases hb : p b
    · rw [hb] at h; simp at h
      have ⟨hm, hp⟩ := ih h
      exact ⟨List.Mem.tail _ hm, hp⟩
    · rw [hb] at h; simp at h
      subst h
      exact ⟨List.Mem.head _, hb⟩

private theorem findPred_none {α : Type} {p : α → Bool} {l : List α}
    (h : findPred p l = none) : ∀ a ∈ l, p a = false := by
  induction l with
  | nil => intro _ hm; cases hm
  | cons b t ih =>
    unfold findPred at h
    cases hb : p b
    · rw [hb] at h; simp at h
      intro a ha
      cases ha with
      | head => exact hb
      | tail _ ha' => exact ih h a ha'
    · rw [hb] at h; simp at h

private theorem findPred_isSome_iff {α : Type} (p : α → Bool) (l : List α) :
    (findPred p l).isSome = true ↔ ∃ a ∈ l, p a = true := by
  cases h : findPred p l with
  | none =>
    constructor
    · intro hc; cases hc
    · intro ⟨a, ha, hpa⟩
      have hf := findPred_none h a ha
      rw [hf] at hpa; cases hpa
  | some a =>
    constructor
    · intro _
      have ⟨ha, hpa⟩ := findPred_some h
      exact ⟨a, ha, hpa⟩
    · intro _; rfl

/-- Constructively extract the two distinct elements of a size-2 predicate on `Fin n'`. -/
private def extractTwo {n' : Nat} (p : Fin n' → Bool) (h2 : setCard p = 2) :
    Σ' (x y : Fin n'), x ≠ y ∧ ∀ z : Fin n', p z = true ↔ z = x ∨ z = y := by
  have hlen : ((List.finRange n').filter p).length = 2 := by
    rw [length_filter_eq_countP]; exact h2
  have hnd : NoDup ((List.finRange n').filter p) := noDup_filter p (noDup_finRange n')
  match heq : (List.finRange n').filter p with
  | [x, y] =>
    rw [heq] at hnd
    have hxy : x ≠ y := by
      cases hnd with
      | cons hnot _ => exact fun h => hnot (by simp [h])
    refine ⟨x, y, hxy, fun z => ?_⟩
    have hmem : z ∈ (List.finRange n').filter p ↔ p z = true := by
      rw [List.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_finRange z, h⟩⟩
    rw [heq] at hmem
    constructor
    · intro hp
      cases hmem.mpr hp with
      | head => exact Or.inl rfl
      | tail _ h2' =>
        cases h2' with
        | head => exact Or.inr rfl
        | tail _ h3' => cases h3'
    · intro hor
      apply hmem.mp
      rcases hor with rfl | rfl
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)
  | [] => rw [heq] at hlen; cases hlen
  | [_] => rw [heq] at hlen; cases hlen
  | _ :: _ :: _ :: _ => rw [heq] at hlen; cases hlen

private theorem finRange_two_eq :
    List.finRange 2 = [(⟨0, by omega⟩ : Fin 2), ⟨1, by omega⟩] := by
  rw [List.finRange_succ, List.finRange_succ]
  rfl

private theorem countP_finRange_lt {N K : Nat} (hK : K ≤ N) :
    (List.finRange N).countP (fun i : Fin N => decide (i.val < K)) = K := by
  induction N generalizing K with
  | zero =>
    have : K = 0 := by omega
    subst this; rfl
  | succ N ih =>
    rw [countP_finRange_succ_last]
    by_cases hKN : K ≤ N
    · have hlt_false : decide (N < K) = false := decide_eq_false (by omega)
      rw [hlt_false, ih hKN]
      simp [b2n]
    · have hKe : K = N + 1 := by omega
      subst hKe
      have hlt_true : decide (N < N + 1) = true := decide_eq_true (by omega)
      have hcongr : (List.finRange N).countP (fun i : Fin N => decide (i.val < N + 1)) =
          (List.finRange N).countP (fun _ : Fin N => true) := by
        apply countP_congr
        intro i _
        have := i.isLt
        exact decide_eq_true (by omega)
      rw [hlt_true, hcongr, countP_eq_length_of_true _ (fun _ => rfl), length_finRange]
      simp [b2n]

/-! ## 1. Balanced Eulerian Orientation for Loopless Multigraphs -/

/-- Out-degree of vertex `v` under orientation `dir` (`dir e = true` means `H.u e → H.v e`). -/
def orientOutDeg {n' q : Nat} (H : Multigraph n' q) (dir : Fin q → Bool) (v : Fin n') : Nat :=
  (List.finRange q).countP (fun e => (if dir e then H.u e else H.v e) == v)

private def activeOutDeg {n' q : Nat} (H : Multigraph n' q) (F : Fin q → Bool)
    (dir : Fin q → Bool) (v : Fin n') : Nat :=
  (List.finRange q).countP (fun e => F e && ((if dir e then H.u e else H.v e) == v))

private def activeInDeg {n' q : Nat} (H : Multigraph n' q) (F : Fin q → Bool)
    (dir : Fin q → Bool) (v : Fin n') : Nat :=
  (List.finRange q).countP (fun e => F e && ((if dir e then H.v e else H.u e) == v))

private def activeDeg {n' q : Nat} (H : Multigraph n' q) (F : Fin q → Bool) (v : Fin n') : Nat :=
  (List.finRange q).countP (fun e => F e && isIncident H v e)

private theorem activeOutDeg_add_inDeg {n' q : Nat} (H : Multigraph n' q)
    (hloopless : ∀ e : Fin q, H.isLoop e = false)
    (F dir : Fin q → Bool) (v : Fin n') :
    activeOutDeg H F dir v + activeInDeg H F dir v = activeDeg H F v := by
  unfold activeOutDeg activeInDeg activeDeg
  rw [← ag_listSum_b2n, ← ag_listSum_b2n, ← ag_listSum_b2n, ← ag_listSum_add]
  apply ag_listSum_congr
  intro e _
  cases hF : F e
  · simp [b2n]
  · unfold isIncident
    have hne : H.u e ≠ H.v e := by
      intro heq
      have hl := hloopless e
      unfold Multigraph.isLoop at hl
      rw [heq, beq_self_eq_true] at hl
      cases hl
    cases hd : dir e <;>
    · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      cases hu : (H.u e == v) <;> cases hv : (H.v e == v)
      · rfl
      · rfl
      · rfl
      · exact absurd ((beq_iff_eq.mp hu).trans (beq_iff_eq.mp hv).symm) hne

private theorem activeDeg_le_countP {n' q : Nat} (H : Multigraph n' q)
    (F : Fin q → Bool) (v : Fin n') :
    activeDeg H F v ≤ (List.finRange q).countP F :=
  countP_le_of_imp _ _ (fun _ h => (Bool.and_eq_true_iff.mp h).1) (List.finRange q)

private theorem activeOutDeg_step {n' q : Nat} (H : Multigraph n' q)
    (P pdir : Fin q → Bool) {e : Fin q} (hPe : P e = false) (dir_e : Bool) (u : Fin n') :
    activeOutDeg H (fun x => (x == e) || P x) (fun x => if x == e then dir_e else pdir x) u =
      activeOutDeg H P pdir u + b2n ((if dir_e then H.u e else H.v e) == u) := by
  unfold activeOutDeg
  have h1 := countP_remove_one
    (fun x => ((x == e) || P x) && ((if (if x == e then dir_e else pdir x) then H.u x else H.v x) == u))
    (noDup_finRange q) (mem_finRange e)
  rw [beq_self_eq_true] at h1
  simp only [Bool.true_or, Bool.true_and, ↓reduceIte] at h1
  have hcongr : (List.finRange q).countP
      (fun x => (x != e) && (((x == e) || P x) &&
        ((if (if x == e then dir_e else pdir x) then H.u x else H.v x) == u))) =
      (List.finRange q).countP (fun x => P x && ((if pdir x then H.u x else H.v x) == u)) := by
    apply countP_congr
    intro x _
    cases hxe : (x == e)
    · simp [bne, hxe]
    · have heq : x = e := beq_iff_eq.mp hxe
      subst x
      simp [hPe]
  rw [hcongr] at h1
  exact h1.symm

private theorem activeInDeg_step {n' q : Nat} (H : Multigraph n' q)
    (P pdir : Fin q → Bool) {e : Fin q} (hPe : P e = false) (dir_e : Bool) (u : Fin n') :
    activeInDeg H (fun x => (x == e) || P x) (fun x => if x == e then dir_e else pdir x) u =
      activeInDeg H P pdir u + b2n ((if dir_e then H.v e else H.u e) == u) := by
  unfold activeInDeg
  have h1 := countP_remove_one
    (fun x => ((x == e) || P x) && ((if (if x == e then dir_e else pdir x) then H.v x else H.u x) == u))
    (noDup_finRange q) (mem_finRange e)
  rw [beq_self_eq_true] at h1
  simp only [Bool.true_or, Bool.true_and, ↓reduceIte] at h1
  have hcongr : (List.finRange q).countP
      (fun x => (x != e) && (((x == e) || P x) &&
        ((if (if x == e then dir_e else pdir x) then H.v x else H.u x) == u))) =
      (List.finRange q).countP (fun x => P x && ((if pdir x then H.v x else H.u x) == u)) := by
    apply countP_congr
    intro x _
    cases hxe : (x == e)
    · simp [bne, hxe]
    · have heq : x = e := beq_iff_eq.mp hxe
      subst x
      simp [hPe]
  rw [hcongr] at h1
  exact h1.symm

/-- Result of greedily extending an edge-simple trail from `v_start` in active edge subset `F`. -/
private structure TrailResult (n' q : Nat) where
  vEnd : Fin n'
  fRem : Fin q → Bool
  pEdges : Fin q → Bool
  pDir : Fin q → Bool

/-- Greedy maximal edge-simple trail extension with explicit fuel. -/
private def extendTrail {n' q : Nat} (H : Multigraph n' q) :
    Nat → Fin n' → (Fin q → Bool) → (Fin q → Bool) → (Fin q → Bool) → TrailResult n' q
  | 0, v, F, P, pdir => ⟨v, F, P, pdir⟩
  | fuel + 1, v, F, P, pdir =>
    match findPred (fun e => F e && isIncident H v e) (List.finRange q) with
    | none => ⟨v, F, P, pdir⟩
    | some e =>
      let dir_e : Bool := (H.u e == v)
      let v' : Fin n' := otherEndpoint H v e
      let F' : Fin q → Bool := fun x => (x != e) && F x
      let P' : Fin q → Bool := fun x => (x == e) || P x
      let pdir' : Fin q → Bool := fun x => if x == e then dir_e else pdir x
      extendTrail H fuel v' F' P' pdir'

private theorem extendTrail_spec {n' q : Nat} (H : Multigraph n' q)
    (v_start : Fin n') (F_init : Fin q → Bool) :
    ∀ (fuel : Nat) (v : Fin n') (F P pdir : Fin q → Bool),
      (List.finRange q).countP F ≤ fuel →
      (∀ x, F x = true → P x = false) →
      (∀ x, (F x || P x) = F_init x) →
      (∀ u : Fin n', activeOutDeg H P pdir u + b2n (u == v) =
        activeInDeg H P pdir u + b2n (u == v_start)) →
      let res := extendTrail H fuel v F P pdir
      activeDeg H res.fRem res.vEnd = 0 ∧
      (∀ x, res.fRem x = true → F x = true) ∧
      (∀ x, res.fRem x = true → res.pEdges x = false) ∧
      (∀ x, (res.fRem x || res.pEdges x) = F_init x) ∧
      (∀ u : Fin n', activeOutDeg H res.pEdges res.pDir u + b2n (u == res.vEnd) =
        activeInDeg H res.pEdges res.pDir u + b2n (u == v_start))
  | 0, v, F, P, pdir, hfuel, hdisj, hunion, hbal => by
    have hF0 : (List.finRange q).countP F = 0 := by omega
    have hdeg0 : activeDeg H F v = 0 := by
      have := activeDeg_le_countP H F v; omega
    exact ⟨hdeg0, fun _ h => h, hdisj, hunion, hbal⟩
  | fuel + 1, v, F, P, pdir, hfuel, hdisj, hunion, hbal => by
    dsimp only [extendTrail]
    cases hfind : findPred (fun e => F e && isIncident H v e) (List.finRange q) with
    | none =>
      have hdeg0 : activeDeg H F v = 0 := by
        unfold activeDeg
        rw [countP_congr (List.finRange q) (fun e _ => findPred_none hfind e (mem_finRange e))]
        exact countP_eq_zero_of_false _ (fun _ => rfl) _
      exact ⟨hdeg0, fun _ h => h, hdisj, hunion, hbal⟩
    | some e =>
      have ⟨_, hpred⟩ := findPred_some hfind
      have ⟨hFe, hinc⟩ := Bool.and_eq_true_iff.mp hpred
      have hPe : P e = false := hdisj e hFe
      let dir_e : Bool := (H.u e == v)
      let v' : Fin n' := otherEndpoint H v e
      let F' : Fin q → Bool := fun x => (x != e) && F x
      let P' : Fin q → Bool := fun x => (x == e) || P x
      let pdir' : Fin q → Bool := fun x => if x == e then dir_e else pdir x
      have htail : (if dir_e then H.u e else H.v e) = v := by
        dsimp only [dir_e]
        split
        · next hu => exact beq_iff_eq.mp hu
        · next hu =>
          have huf : (H.u e == v) = false := by
            cases h : (H.u e == v)
            · rfl
            · exact absurd h hu
          unfold isIncident at hinc
          rw [huf, Bool.false_or] at hinc
          exact beq_iff_eq.mp hinc
      have hhead : (if dir_e then H.v e else H.u e) = v' := rfl
      have hfuel' : (List.finRange q).countP F' ≤ fuel := by
        have hrem := countP_remove_one F (noDup_finRange q) (mem_finRange e)
        rw [hFe] at hrem
        change (List.finRange q).countP F' + 1 = (List.finRange q).countP F at hrem
        omega
      have hdisj' : ∀ x, F' x = true → P' x = false := by
        intro x hx
        have ⟨hne, hFx⟩ := Bool.and_eq_true_iff.mp hx
        have hPx := hdisj x hFx
        have hxe : (x == e) = false := by
          cases h : (x == e)
          · rfl
          · simp [bne, h] at hne
        simp [P', hxe, hPx]
      have hunion' : ∀ x, (F' x || P' x) = F_init x := by
        intro x
        cases hxe : (x == e)
        · have hne : (x != e) = true := by simp [bne, hxe]
          simpa [F', P', hxe, hne] using hunion x
        · have heq : x = e := beq_iff_eq.mp hxe
          subst x
          have h1 := hunion e
          rw [hFe, Bool.true_or] at h1
          simp [F', P', ← h1]
      have hbal' : ∀ u : Fin n', activeOutDeg H P' pdir' u + b2n (u == v') =
          activeInDeg H P' pdir' u + b2n (u == v_start) := by
        intro u
        have ho := activeOutDeg_step H P pdir hPe dir_e u
        have hi := activeInDeg_step H P pdir hPe dir_e u
        rw [htail] at ho
        rw [hhead] at hi
        have hsymm1 : (v == u) = (u == v) := by
          cases h1 : (v == u) <;> cases h2 : (u == v)
          · rfl
          · exact absurd (beq_iff_eq.mp h2).symm (fun heq => by rw [heq, beq_self_eq_true] at h1; cases h1)
          · exact absurd (beq_iff_eq.mp h1).symm (fun heq => by rw [heq, beq_self_eq_true] at h2; cases h2)
          · rfl
        have hsymm2 : (v' == u) = (u == v') := by
          cases h1 : (v' == u) <;> cases h2 : (u == v')
          · rfl
          · exact absurd (beq_iff_eq.mp h2).symm (fun heq => by rw [heq, beq_self_eq_true] at h1; cases h1)
          · exact absurd (beq_iff_eq.mp h1).symm (fun heq => by rw [heq, beq_self_eq_true] at h2; cases h2)
          · rfl
        rw [hsymm1] at ho
        rw [hsymm2] at hi
        have hb := hbal u
        change activeOutDeg H P' pdir' u = _ at ho
        change activeInDeg H P' pdir' u = _ at hi
        omega
      have ⟨hs1, hs2, hs3, hs4, hs5⟩ := extendTrail_spec H v_start F_init fuel v' F' P' pdir'
        hfuel' hdisj' hunion' hbal'
      exact ⟨hs1, fun x hx => (Bool.and_eq_true_iff.mp (hs2 x hx)).2, hs3, hs4, hs5⟩

private theorem extendTrail_count_lt {n' q : Nat} (H : Multigraph n' q)
    (v_start : Fin n') (F : Fin q → Bool) (hpos : 0 < activeDeg H F v_start) :
    let res := extendTrail H ((List.finRange q).countP F) v_start F (fun _ => false) (fun _ => false)
    (List.finRange q).countP res.fRem < (List.finRange q).countP F := by
  have hFpos : 0 < (List.finRange q).countP F := by
    have := activeDeg_le_countP H F v_start; omega
  dsimp only
  generalize hfc : (List.finRange q).countP F = n
  cases n with
  | zero => omega
  | succ fuel =>
    dsimp only [extendTrail]
    cases hfind : findPred (fun e => F e && isIncident H v_start e) (List.finRange q) with
    | none =>
      exfalso
      have h0 : activeDeg H F v_start = 0 := by
        unfold activeDeg
        rw [countP_congr (List.finRange q) (fun e _ => findPred_none hfind e (mem_finRange e))]
        exact countP_eq_zero_of_false _ (fun _ => rfl) _
      omega
    | some e =>
      have ⟨_, hpred⟩ := findPred_some hfind
      have ⟨hFe, hinc⟩ := Bool.and_eq_true_iff.mp hpred
      let dir_e : Bool := (H.u e == v_start)
      let v' : Fin n' := otherEndpoint H v_start e
      let F' : Fin q → Bool := fun x => (x != e) && F x
      let P' : Fin q → Bool := fun x => (x == e) || false
      let pdir' : Fin q → Bool := fun x => if x == e then dir_e else false
      have hfuel' : (List.finRange q).countP F' ≤ fuel := by
        have hrem := countP_remove_one F (noDup_finRange q) (mem_finRange e)
        rw [hFe] at hrem
        change (List.finRange q).countP F' + 1 = (List.finRange q).countP F at hrem
        omega
      have hspec := extendTrail_spec H v_start F fuel v' F' P' pdir' hfuel'
        (fun x hx => by
          have ⟨hne, _⟩ := Bool.and_eq_true_iff.mp hx
          have hxe : (x == e) = false := by cases h : (x == e); rfl; simp [bne, h] at hne
          simp [P', hxe])
        (fun x => by
          cases hxe : (x == e)
          · simp [F', P', bne, hxe]
          · have heq : x = e := beq_iff_eq.mp hxe
            subst x; simp [F', P', hFe])
        (fun u => by
          have ho := activeOutDeg_step H (fun _ => false) (fun _ => false) (e := e) rfl dir_e u
          have hi := activeInDeg_step H (fun _ => false) (fun _ => false) (e := e) rfl dir_e u
          have htail : (if dir_e then H.u e else H.v e) = v_start := by
            dsimp only [dir_e]
            split
            · next hu => exact beq_iff_eq.mp hu
            · next hu =>
              have huf : (H.u e == v_start) = false := by
                cases h : (H.u e == v_start)
                · rfl
                · exact absurd h hu
              unfold isIncident at hinc
              rw [huf, Bool.false_or] at hinc
              exact beq_iff_eq.mp hinc
          have hz1 : activeOutDeg H (fun _ => false) (fun _ => false) u = 0 :=
            countP_eq_zero_of_false _ (fun _ => rfl) _
          have hz2 : activeInDeg H (fun _ => false) (fun _ => false) u = 0 :=
            countP_eq_zero_of_false _ (fun _ => rfl) _
          have hsymm1 : (v_start == u) = (u == v_start) := by
            cases h1 : (v_start == u) <;> cases h2 : (u == v_start)
            · rfl
            · exact absurd (beq_iff_eq.mp h2).symm (fun heq => by rw [heq, beq_self_eq_true] at h1; cases h1)
            · exact absurd (beq_iff_eq.mp h1).symm (fun heq => by rw [heq, beq_self_eq_true] at h2; cases h2)
            · rfl
          have hsymm2 : (v' == u) = (u == v') := by
            cases h1 : (v' == u) <;> cases h2 : (u == v')
            · rfl
            · exact absurd (beq_iff_eq.mp h2).symm (fun heq => by rw [heq, beq_self_eq_true] at h1; cases h1)
            · exact absurd (beq_iff_eq.mp h1).symm (fun heq => by rw [heq, beq_self_eq_true] at h2; cases h2)
            · rfl
          rw [htail, hz1, hsymm1] at ho
          rw [hz2] at hi
          change activeOutDeg H P' pdir' u = _ at ho
          change activeInDeg H P' pdir' u = _ at hi
          have hhead : (if dir_e then H.v e else H.u e) = v' := rfl
          rw [hhead, hsymm2] at hi
          omega)
      have hsub := hspec.2.1
      have hle : (List.finRange q).countP (extendTrail H fuel v' F' P' pdir').fRem ≤
          (List.finRange q).countP F' :=
        countP_le_of_imp _ _ hsub (List.finRange q)
      change (List.finRange q).countP (extendTrail H fuel v' F' P' pdir').fRem < fuel + 1
      omega

private theorem active_split_combine {n' q : Nat} (H : Multigraph n' q)
    (F F_rem P dir_rem pdir : Fin q → Bool)
    (hdisj : ∀ x, F_rem x = true → P x = false)
    (hunion : ∀ x, (F_rem x || P x) = F x) :
    let dir : Fin q → Bool := fun x => if P x then pdir x else dir_rem x
    (∀ u, activeOutDeg H F dir u = activeOutDeg H F_rem dir_rem u + activeOutDeg H P pdir u) ∧
    (∀ u, activeInDeg H F dir u = activeInDeg H F_rem dir_rem u + activeInDeg H P pdir u) ∧
    (∀ u, activeDeg H F u = activeDeg H F_rem u + activeDeg H P u) := by
  intro dir
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩
  · unfold activeOutDeg
    rw [← ag_countP_or_disj _ _ (fun x hx => by
      have hFx := (Bool.and_eq_true_iff.mp hx).1
      simp [hdisj x hFx])]
    apply countP_congr
    intro x _
    have hu := hunion x
    cases hFr : F_rem x <;> cases hPx : P x
    · rw [hFr, hPx] at hu; simp [← hu]
    · rw [hFr, hPx] at hu; simp [← hu, dir, hPx]
    · rw [hFr, hPx] at hu; simp [← hu, dir, hPx]
    · have := hdisj x hFr; rw [hPx] at this; cases this
  · unfold activeInDeg
    rw [← ag_countP_or_disj _ _ (fun x hx => by
      have hFx := (Bool.and_eq_true_iff.mp hx).1
      simp [hdisj x hFx])]
    apply countP_congr
    intro x _
    have hu := hunion x
    cases hFr : F_rem x <;> cases hPx : P x
    · rw [hFr, hPx] at hu; simp [← hu]
    · rw [hFr, hPx] at hu; simp [← hu, dir, hPx]
    · rw [hFr, hPx] at hu; simp [← hu, dir, hPx]
    · have := hdisj x hFr; rw [hPx] at this; cases this
  · unfold activeDeg
    rw [← ag_countP_or_disj _ _ (fun x hx => by
      have hFx := (Bool.and_eq_true_iff.mp hx).1
      simp [hdisj x hFx])]
    apply countP_congr
    intro x _
    have hu := hunion x
    cases hFr : F_rem x <;> cases hPx : P x
    · rw [hFr, hPx] at hu; simp [← hu]
    · rw [hFr, hPx] at hu; simp [← hu]
    · rw [hFr, hPx] at hu; simp [← hu]
    · have := hdisj x hFr; rw [hPx] at this; cases this

private theorem balanced_orientation_subset {n' q : Nat} (H : Multigraph n' q)
    (hloopless : ∀ e : Fin q, H.isLoop e = false) :
    ∀ (c : Nat) (F : Fin q → Bool), (List.finRange q).countP F = c →
      ∃ dir : Fin q → Bool, ∀ v : Fin n',
        activeOutDeg H F dir v ≤ activeInDeg H F dir v + 1 ∧
        activeInDeg H F dir v ≤ activeOutDeg H F dir v + 1 := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro F hc
    by_cases hc0 : c = 0
    · refine ⟨fun _ => false, fun v => ?_⟩
      have h0 : activeDeg H F v = 0 := by
        have := activeDeg_le_countP H F v; omega
      have hsum := activeOutDeg_add_inDeg H hloopless F (fun _ => false) v
      exact ⟨by omega, by omega⟩
    · cases Classical.em (∃ v0 : Fin n', activeDeg H F v0 % 2 = 1) with
      | inl hodd =>
        have ⟨v0, hv0_odd⟩ := hodd
        have hv0_pos : 0 < activeDeg H F v0 := by omega
        let res := extendTrail H ((List.finRange q).countP F) v0 F (fun _ => false) (fun _ => false)
        have hspec := extendTrail_spec H v0 F ((List.finRange q).countP F) v0 F (fun _ => false) (fun _ => false)
          (Nat.le_refl _) (fun _ _ => rfl) (fun x => by simp)
          (fun u => by
            have hz1 : activeOutDeg H (fun _ => false) (fun _ => false) u = 0 :=
              countP_eq_zero_of_false _ (fun _ => rfl) _
            have hz2 : activeInDeg H (fun _ => false) (fun _ => false) u = 0 :=
              countP_eq_zero_of_false _ (fun _ => rfl) _
            rw [hz1, hz2])
        have ⟨hstuck, _, hdisj, hunion, hbal⟩ := hspec
        change activeDeg H res.fRem res.vEnd = 0 at hstuck
        change ∀ u : Fin n', activeOutDeg H res.pEdges res.pDir u + b2n (u == res.vEnd) =
          activeInDeg H res.pEdges res.pDir u + b2n (u == v0) at hbal
        have hlt : (List.finRange q).countP res.fRem < c := by
          rw [← hc]; exact extendTrail_count_lt H v0 F hv0_pos
        have ⟨dir_rem, hdir_rem⟩ := ih ((List.finRange q).countP res.fRem) hlt res.fRem rfl
        let dir : Fin q → Bool := fun x => if res.pEdges x then res.pDir x else dir_rem x
        have ⟨hout, hin, hdeg⟩ := active_split_combine H F res.fRem res.pEdges dir_rem res.pDir hdisj hunion
        change ∀ u, activeOutDeg H F dir u = activeOutDeg H res.fRem dir_rem u + activeOutDeg H res.pEdges res.pDir u at hout
        change ∀ u, activeInDeg H F dir u = activeInDeg H res.fRem dir_rem u + activeInDeg H res.pEdges res.pDir u at hin
        refine ⟨dir, fun u => ?_⟩
        have hru := hdir_rem u
        have hou := hout u
        have hiu := hin u
        have hdu := hdeg u
        have hbu := hbal u
        by_cases hveq : res.vEnd = v0
        · rw [hveq] at hbu
          exact ⟨by omega, by omega⟩
        · by_cases hu0 : u = v0
          · subst u
            have hne_b : (v0 == res.vEnd) = false := by
              cases h : (v0 == res.vEnd)
              · rfl
              · exact absurd (beq_iff_eq.mp h).symm hveq
            rw [hne_b, beq_self_eq_true] at hbu
            unfold b2n at hbu; simp at hbu
            have hPsum := activeOutDeg_add_inDeg H hloopless res.pEdges res.pDir v0
            have hRsum := activeOutDeg_add_inDeg H hloopless res.fRem dir_rem v0
            exact ⟨by omega, by omega⟩
          · by_cases hue : u = res.vEnd
            · subst hue
              have hne_b : (res.vEnd == v0) = false := by
                cases h : (res.vEnd == v0)
                · rfl
                · exact absurd (beq_iff_eq.mp h) hveq
              rw [hne_b, beq_self_eq_true] at hbu
              unfold b2n at hbu; simp at hbu
              have hRsum := activeOutDeg_add_inDeg H hloopless res.fRem dir_rem res.vEnd
              exact ⟨by omega, by omega⟩
            · have hb1 : (u == res.vEnd) = false := by
                cases h : (u == res.vEnd); rfl; exact absurd (beq_iff_eq.mp h) hue
              have hb2 : (u == v0) = false := by
                cases h : (u == v0); rfl; exact absurd (beq_iff_eq.mp h) hu0
              rw [hb1, hb2] at hbu
              exact ⟨by omega, by omega⟩
      | inr hall_even =>
        have heven : ∀ v : Fin n', activeDeg H F v % 2 = 0 := by
          intro v
          have hnot : activeDeg H F v % 2 ≠ 1 := fun h => hall_even ⟨v, h⟩
          omega
        have ⟨e0, _, hFe0⟩ := (countP_pos_iff F (List.finRange q)).mp (by omega)
        let v0 := H.u e0
        have hv0_pos : 0 < activeDeg H F v0 :=
          (countP_pos_iff _ _).mpr ⟨e0, mem_finRange e0, by simp [v0, hFe0, isIncident]⟩
        let res := extendTrail H ((List.finRange q).countP F) v0 F (fun _ => false) (fun _ => false)
        have hspec := extendTrail_spec H v0 F ((List.finRange q).countP F) v0 F (fun _ => false) (fun _ => false)
          (Nat.le_refl _) (fun _ _ => rfl) (fun x => by simp)
          (fun u => by
            have hz1 : activeOutDeg H (fun _ => false) (fun _ => false) u = 0 :=
              countP_eq_zero_of_false _ (fun _ => rfl) _
            have hz2 : activeInDeg H (fun _ => false) (fun _ => false) u = 0 :=
              countP_eq_zero_of_false _ (fun _ => rfl) _
            rw [hz1, hz2])
        have ⟨hstuck, _, hdisj, hunion, hbal⟩ := hspec
        change activeDeg H res.fRem res.vEnd = 0 at hstuck
        change ∀ u : Fin n', activeOutDeg H res.pEdges res.pDir u + b2n (u == res.vEnd) =
          activeInDeg H res.pEdges res.pDir u + b2n (u == v0) at hbal
        have hveq : res.vEnd = v0 := by
          apply Classical.byContradiction
          intro hne
          have hbu := hbal res.vEnd
          have hne_b : (res.vEnd == v0) = false := by
            cases h : (res.vEnd == v0); rfl; exact absurd (beq_iff_eq.mp h) hne
          rw [hne_b, beq_self_eq_true] at hbu
          unfold b2n at hbu; simp at hbu
          have hPsum := activeOutDeg_add_inDeg H hloopless res.pEdges res.pDir res.vEnd
          have ⟨_, _, hdeg⟩ := active_split_combine H F res.fRem res.pEdges (fun _ => false) res.pDir hdisj hunion
          have hde := hdeg res.vEnd
          have hev := heven res.vEnd
          omega
        have hlt : (List.finRange q).countP res.fRem < c := by
          rw [← hc]; exact extendTrail_count_lt H v0 F hv0_pos
        have ⟨dir_rem, hdir_rem⟩ := ih ((List.finRange q).countP res.fRem) hlt res.fRem rfl
        let dir : Fin q → Bool := fun x => if res.pEdges x then res.pDir x else dir_rem x
        have ⟨hout, hin, _⟩ := active_split_combine H F res.fRem res.pEdges dir_rem res.pDir hdisj hunion
        change ∀ u, activeOutDeg H F dir u = activeOutDeg H res.fRem dir_rem u + activeOutDeg H res.pEdges res.pDir u at hout
        change ∀ u, activeInDeg H F dir u = activeInDeg H res.fRem dir_rem u + activeInDeg H res.pEdges res.pDir u at hin
        refine ⟨dir, fun u => ?_⟩
        have hru := hdir_rem u
        have hou := hout u
        have hiu := hin u
        have hbu := hbal u
        rw [hveq] at hbu
        exact ⟨by omega, by omega⟩

/-- **Balanced Eulerian Orientation for Loopless Multigraphs**:
Every finite loopless multigraph `H` admits an orientation `dir` such that every vertex `v`
has out-degree at most `⌈deg_H(v) / 2⌉ = (incDeg H v + 1) / 2`. -/
theorem balanced_orientation_loopless {n' q : Nat} (H : Multigraph n' q)
    (hloopless : ∀ e : Fin q, H.isLoop e = false) :
    ∃ dir : Fin q → Bool, ∀ v : Fin n', orientOutDeg H dir v ≤ (incDeg H v + 1) / 2 := by
  have ⟨dir, hdir⟩ := balanced_orientation_subset H hloopless
    ((List.finRange q).countP (fun _ => true)) (fun _ => true) rfl
  refine ⟨dir, fun v => ?_⟩
  have h1 := (hdir v).1
  have hsum := activeOutDeg_add_inDeg H hloopless (fun _ => true) dir v
  have ho_eq : activeOutDeg H (fun _ => true) dir v = orientOutDeg H dir v := by
    unfold activeOutDeg orientOutDeg
    apply countP_congr; intro _ _; simp
  have hd_eq : activeDeg H (fun _ => true) v = incDeg H v := by
    unfold activeDeg incDeg
    apply countP_congr; intro _ _; simp
  rw [ho_eq, hd_eq] at hsum
  rw [ho_eq] at h1
  omega

/-! ## 2. 3-Port Child Atom Solver (`n' = 2`, Lemma 3.4) -/

private theorem atomEdgeKind_beq_iff {k : Nat} (a b : AtomEdgeKind k) :
    (a == b) = true ↔ a = b :=
  beq_iff_eq

/-- **Lemma 3.4 (3-Port Child Atom Solver, `n' = 2`, `m_a = 3`)**:
Solves any 3-port child atom for `k ≥ 3` and `L ≥ 4k - 5` directly via
`KriesellPilot.three_port_child_unused_allocation`. -/
theorem solveThreePortAtom {k L M : Nat} (hk : 3 ≤ k) (hL : 4 * k - 5 ≤ L)
    (inst : ChildAtomInstance k L 2 M) :
    Nonempty (ChildAtomPlan k L 2 M inst) := by
  let v0 : Fin 2 := ⟨0, by omega⟩
  let v1 : Fin 2 := ⟨1, by omega⟩
  have hv01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; simp [v0, v1] at this
  have hfr2 : List.finRange 2 = [v0, v1] := finRange_two_eq
  have hno3 : ∀ h : Fin M, inst.kind h ≠ .h0_3 := by
    intro h h3
    have hc := inst.inc_card h
    rw [h3] at hc
    dsimp only at hc
    have hle := setCard_le_n (inst.inc h)
    omega
  have hinc_all : ∀ h : Fin M, inst.inc h v0 = true ∧ inst.inc h v1 = true := by
    intro h
    have hc := inst.inc_card h
    have h2 : setCard (inst.inc h) = 2 := by
      cases hk' : inst.kind h with
      | h0_3 => exact absurd hk' (hno3 h)
      | h0_2 => simpa [hk'] using hc
      | i0_3 => simpa [hk'] using hc
      | qEdge _ => simpa [hk'] using hc
    unfold setCard at h2
    rw [hfr2, countP_cons_b2n, countP_cons_b2n] at h2
    simp only [List.countP_nil, Nat.add_zero] at h2
    cases h0 : inst.inc h v0 <;> cases h1 : inst.inc h v1 <;> simp [b2n, h0, h1] at h2 ⊢
  let isH02 : Fin M → Bool := fun h => match inst.kind h with | .h0_2 => true | _ => false
  let isI03 : Fin M → Bool := fun h => match inst.kind h with | .i0_3 => true | _ => false
  let isQ   : Fin M → Bool := fun h => (inst.kind h).isQEdge
  let f_01 := inst.b2FreeAt v0
  let f_02 := inst.b2FreeAt v1
  let u_01 := inst.bUsed v0
  let u_02 := inst.bUsed v1
  let e_01 := f_01 + u_01
  let e_02 := f_02 + u_02
  let e_12 := (List.finRange M).countP isH02
  let f_t  := (List.finRange M).countP isI03
  let cQ   := (List.finRange M).countP isQ
  let t    := f_t + cQ
  have hM_part : e_12 + f_t + cQ = M := by
    have h1 := ag_countP_or3_disj isH02 isI03 isQ
      (fun h hh => by cases hk' : inst.kind h <;> simp [isH02, isI03, hk'] at hh ⊢)
      (fun h hh => by cases hk' : inst.kind h <;> simp [isH02, isQ, AtomEdgeKind.isQEdge, hk'] at hh ⊢)
      (fun h hh => by cases hk' : inst.kind h <;> simp [isI03, isQ, AtomEdgeKind.isQEdge, hk'] at hh ⊢)
      (List.finRange M)
    have hall : (List.finRange M).countP (fun h => (isH02 h || isI03 h) || isQ h) = M := by
      rw [countP_eq_length_of_true _ (fun h => by
        cases hk' : inst.kind h with
        | h0_3 => exact absurd hk' (hno3 h)
        | h0_2 => simp [isH02, hk']
        | i0_3 => simp [isI03, hk']
        | qEdge _ => simp [isQ, AtomEdgeKind.isQEdge, hk']), length_finRange]
    omega
  have hd0 : e_01 + e_02 + t = L := by
    have hdt := inst.deg_t0_eq
    rw [hfr2] at hdt
    simp only [listSum, Nat.add_zero] at hdt
    refine (congrArg (e_01 + e_02 + ·) ?_).trans hdt
    dsimp only [t, f_t, cQ]
    rw [← ag_countP_or_disj isI03 isQ
      (fun h hh => by cases hk' : inst.kind h <;> simp [isI03, isQ, AtomEdgeKind.isQEdge, hk'] at hh ⊢)
      (List.finRange M)]
    apply countP_congr
    intro h _
    dsimp only [isI03, isQ, AtomEdgeKind.isQEdge]
    cases inst.kind h <;> rfl
  have hcross_all : ∀ (v : Fin 2) (h : Fin M),
      atomEdgeCrosses inst.inc inst.kind (fun x => x == v) h = true := by
    intro v h
    have ⟨h0, h1⟩ := hinc_all h
    have hv_any : (List.finRange 2).any (fun x => inst.inc h x && (x == v)) = true :=
      List.any_eq_true.mpr ⟨v, mem_finRange v, by
        simp only [beq_self_eq_true, Bool.and_true]
        match v with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h1⟩
    have hv_not : (List.finRange 2).any (fun y => inst.inc h y && !(y == v)) = true := by
      match v with
      | ⟨0, hlt0⟩ =>
        exact List.any_eq_true.mpr ⟨v1, mem_finRange v1, by
          have hne : (v1 == (⟨0, hlt0⟩ : Fin 2)) = false := rfl
          rw [h1, hne]; rfl⟩
      | ⟨1, hlt1⟩ =>
        exact List.any_eq_true.mpr ⟨v0, mem_finRange v0, by
          have hne : (v0 == (⟨1, hlt1⟩ : Fin 2)) = false := rfl
          rw [h0, hne]; rfl⟩
    unfold atomEdgeCrosses
    cases inst.kind h <;> simp [hv_any, hv_not]
  have hdeg_v0 : inst.vertexDeg v0 = e_01 + e_12 + t := by
    unfold ChildAtomInstance.vertexDeg atomCutSize
    rw [countP_eq_length_of_true _ (hcross_all v0), length_finRange, hfr2]
    have hne10 : (v1 == v0) = false := rfl
    simp only [listSum]
    simp only [beq_self_eq_true, hne10, Bool.false_eq_true]
    simp only [↓reduceIte, Nat.add_zero]
    change M + e_01 = e_01 + e_12 + t
    omega
  have hdeg_v1 : inst.vertexDeg v1 = e_02 + e_12 + t := by
    unfold ChildAtomInstance.vertexDeg atomCutSize
    rw [countP_eq_length_of_true _ (hcross_all v1), length_finRange, hfr2]
    have hne01 : (v0 == v1) = false := rfl
    simp only [listSum]
    simp only [beq_self_eq_true, hne01, Bool.false_eq_true]
    simp only [↓reduceIte, Nat.zero_add, Nat.add_zero]
    change M + e_02 = e_02 + e_12 + t
    omega
  have hd1 : L ≤ e_01 + e_12 + t := by
    rw [← hdeg_v0]
    exact inst.cut_ge (fun x => x == v0) ⟨v0, beq_self_eq_true _⟩
  have hd2 : L ≤ e_02 + e_12 + t := by
    rw [← hdeg_v1]
    exact inst.cut_ge (fun x => x == v1) ⟨v1, beq_self_eq_true _⟩
  have hf0 : k - 2 ≤ f_01 + f_02 + f_t := by
    have hu := inst.unused_t0_ge
    rw [hfr2] at hu
    simp only [listSum, Nat.add_zero] at hu
    exact Nat.le_trans hu (Nat.le_of_eq
      (congrArg (f_01 + f_02 + ·) (countP_congr (List.finRange M) (fun h _ => by dsimp only [isI03]; cases inst.kind h <;> rfl))))
  -- Classify colors `Fin k` by whether `E_i ≠ ∅`, else whether `b2UsedAt i v0 ≥ 1`.
  let firstQ : Fin k → Option (Fin M) := fun i =>
    findPred (fun h => match inst.kind h with | .qEdge j => j == i | _ => false) (List.finRange M)
  let hasQ : Fin k → Bool := fun i => (firstQ i).isSome
  let p_3 := (List.finRange k).countP hasQ
  let k_1 := (List.finRange k).countP (fun i => !hasQ i && decide (1 ≤ inst.b2UsedAt i v0))
  let k_2 := (List.finRange k).countP (fun i => !hasQ i && !decide (1 ≤ inst.b2UsedAt i v0))
  have hpk_eq : p_3 + (k_1 + k_2) = k := by
    have h1 := countP_add_compl hasQ (List.finRange k)
    have h2 := countP_add_diff (fun i => !hasQ i) (fun i => decide (1 ≤ inst.b2UsedAt i v0)) (List.finRange k)
    rw [length_finRange] at h1
    change p_3 + (List.finRange k).countP (fun i => !hasQ i) = k at h1
    change (List.finRange k).countP (fun i => !hasQ i) = k_1 + k_2 at h2
    omega
  have hk1 : k_1 ≤ e_01 - f_01 := by
    have heq : e_01 - f_01 = u_01 := by omega
    rw [heq]
    unfold k_1 u_01 ChildAtomInstance.bUsed
    rw [← ag_listSum_b2n]
    apply ag_listSum_le
    intro i _
    cases hasQ i
    · by_cases hpos : 1 ≤ inst.b2UsedAt i v0
      · rw [decide_eq_true hpos]; exact hpos
      · rw [decide_eq_false hpos]; exact Nat.zero_le _
    · exact Nat.zero_le _
  have hk2 : k_2 ≤ e_02 - f_02 := by
    have heq : e_02 - f_02 = u_02 := by omega
    rw [heq]
    unfold k_2 u_02 ChildAtomInstance.bUsed
    rw [← ag_listSum_b2n]
    apply ag_listSum_le
    intro i _
    cases hqi : hasQ i
    · by_cases hpos : 1 ≤ inst.b2UsedAt i v0
      · rw [decide_eq_true hpos]; exact Nat.zero_le _
      · rw [decide_eq_false hpos]
        change 1 ≤ inst.b2UsedAt i v1
        have hcp := inst.color_used_pos i
        rw [hfr2] at hcp
        simp only [listSum, Nat.add_zero] at hcp
        have hq0 : (List.finRange M).countP (fun h => inst.kind h == .qEdge i) = 0 := by
          apply countP_eq_zero_of_false
          intro h
          cases hk_eq : (inst.kind h == .qEdge i)
          · rfl
          · exfalso
            have hk' : inst.kind h = .qEdge i := (atomEdgeKind_beq_iff _ _).mp hk_eq
            have hs : hasQ i = true := (findPred_isSome_iff _ _).mpr
              ⟨h, mem_finRange h, by simp [hk']⟩
            rw [hqi] at hs; cases hs
        rw [hq0] at hcp
        omega
    · exact Nat.zero_le _
  have hp3_le_cQ : p_3 ≤ cQ := by
    have hfin : ∀ i : Fin k, hasQ i = true →
        ∃ h : Fin M, firstQ i = some h ∧ inst.kind h = .qEdge i := by
      intro i hi
      cases hf : firstQ i with
      | none => simp [hasQ, hf] at hi
      | some h =>
        have ⟨_, hp⟩ := findPred_some hf
        cases hk' : inst.kind h with
        | qEdge j =>
          rw [hk'] at hp
          exact ⟨h, rfl, hk'.trans (congrArg AtomEdgeKind.qEdge (beq_iff_eq.mp hp))⟩
        | h0_3 => rw [hk'] at hp; cases hp
        | h0_2 => rw [hk'] at hp; cases hp
        | i0_3 => rw [hk'] at hp; cases hp
    by_cases hM0 : M = 0
    · subst hM0
      have hp0 : p_3 = 0 := by
        apply countP_eq_zero_of_false
        intro i
        cases hqi : hasQ i
        · rfl
        · have ⟨h, _, _⟩ := hfin i hqi
          exact Fin.elim0 h
      omega
    · let dflt : Fin M := ⟨0, by omega⟩
      apply ag_countP_le_of_inj (List.finRange k) (List.finRange M) hasQ isQ
        (fun i => match firstQ i with | some h => h | none => dflt)
        (noDup_finRange k)
      · intro i _ hi
        have ⟨h, hf, hkh⟩ := hfin i hi
        rw [hf]
        exact ⟨mem_finRange h, by simp [isQ, hkh, AtomEdgeKind.isQEdge]⟩
      · intro i1 _ i2 _ hi1 hi2 heq
        have ⟨h1, hf1, hk1'⟩ := hfin i1 hi1
        have ⟨h2, hf2, hk2'⟩ := hfin i2 hi2
        rw [hf1, hf2] at heq
        subst heq
        rw [hk1'] at hk2'
        exact AtomEdgeKind.qEdge.inj hk2'
  let r_3 := cQ - p_3
  have hpr : p_3 + r_3 = t - f_t := by omega
  have hut : f_t < t → k_1 + k_2 ≤ k - 1 := by
    intro hlt
    have hcQ_pos : 0 < cQ := by omega
    have ⟨h, _, hQh⟩ := (countP_pos_iff isQ (List.finRange M)).mp hcQ_pos
    cases hk' : inst.kind h with
    | qEdge i0 =>
      have hi0 : hasQ i0 = true :=
        (findPred_isSome_iff _ _).mpr ⟨h, mem_finRange h, by simp [hk']⟩
      have hp3_pos : 0 < p_3 := (countP_pos_iff hasQ (List.finRange k)).mpr ⟨i0, mem_finRange i0, hi0⟩
      omega
    | h0_3 => simp [isQ, AtomEdgeKind.isQEdge, hk'] at hQh
    | h0_2 => simp [isQ, AtomEdgeKind.isQEdge, hk'] at hQh
    | i0_3 => simp [isQ, AtomEdgeKind.isQEdge, hk'] at hQh
  have hbridge : k_1 + k_2 ≤ e_12 + f_t :=
    three_port_threshold_sufficient k L e_01 e_02 e_12 t f_01 f_02 f_t k_1 k_2
      (by omega) hd0 hd1 hd2 (by omega) (by omega) (by omega) hf0 hk1 hk2 (by omega) hut
  have ⟨r31, r32, hr3_eq, hu1, hu2⟩ :=
    three_port_child_unused_allocation k L e_01 e_02 e_12 t f_01 f_02 f_t k_1 k_2 p_3 r_3
      hk hL hd0 hd1 hd2 (by omega) (by omega) (by omega) hf0 hk1 hk2 (by omega) hpr hut
  -- Construct `assign` and `attach` explicitly via filtered lists.
  let bridgePool : List (Fin M) := (List.finRange M).filter (fun h => isH02 h || isI03 h)
  let needColors : List (Fin k) := (List.finRange k).filter (fun i => !hasQ i)
  have hnd_bp : NoDup bridgePool := noDup_filter _ (noDup_finRange M)
  have hnd_nc : NoDup needColors := noDup_filter _ (noDup_finRange k)
  have hlen_bp : bridgePool.length = e_12 + f_t := by
    rw [length_filter_eq_countP]
    exact ag_countP_or_disj isH02 isI03
      (fun h hh => by cases hk' : inst.kind h <;> simp [isH02, isI03, hk'] at hh ⊢)
      (List.finRange M)
  have hlen_nc : needColors.length = k_1 + k_2 := by
    rw [length_filter_eq_countP]
    exact countP_add_diff (fun i => !hasQ i) (fun i => decide (1 ≤ inst.b2UsedAt i v0)) (List.finRange k)
  let assign : Fin M → Option (Fin k × Fin 2 × Fin 2) := fun h =>
    match inst.kind h with
    | .qEdge i => if firstQ i == some h then some (i, v0, v1) else none
    | .h0_2 | .i0_3 =>
      if hm : h ∈ bridgePool then
        let idx := findFin bridgePool h hm
        if hlt : idx.val < needColors.length then
          some (needColors[idx.val]'hlt, v0, v1)
        else
          none
      else
        none
    | .h0_3 => none
  let remQ : List (Fin M) := (List.finRange M).filter (fun h => isQ h && (assign h).isNone)
  have hnd_remQ : NoDup remQ := noDup_filter _ (noDup_finRange M)
  let attach : Fin M → Option (Fin 2) := fun h =>
    if hm : h ∈ remQ then
      if (findFin remQ h hm).val < r31 then some v0 else some v1
    else
      none
  -- Exact counts under `assign` and `attach`.
  have htrim_count : ∀ v : Fin 2, trimUsedH0 inst assign v = k_1 + k_2 := by
    intro v
    have hbv : ((v0 == v) || (v1 == v)) = true := by
      match v with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have h1 : trimUsedH0 inst assign v =
        bridgePool.countP (fun h =>
          if hm : h ∈ bridgePool then decide ((findFin bridgePool h hm).val < needColors.length) else false) := by
      unfold trimUsedH0
      change _ = ((List.finRange M).filter (fun h => isH02 h || isI03 h)).countP
          (fun h => if hm : h ∈ bridgePool then decide ((findFin bridgePool h hm).val < needColors.length) else false)
      rw [countP_filter_and]
      apply countP_congr
      intro h _
      cases hk' : inst.kind h with
      | h0_3 => exact absurd hk' (hno3 h)
      | qEdge _ => simp [AtomEdgeKind.isH0Plus, isH02, isI03, hk']
      | h0_2 =>
        have hbp : (isH02 h || isI03 h) = true := by simp [isH02, hk']
        have hm : h ∈ bridgePool := List.mem_filter.mpr ⟨mem_finRange h, hbp⟩
        rw [hbp, Bool.true_and]
        dsimp only [assign]
        simp only [AtomEdgeKind.isH0Plus, hk', Bool.true_and, hm, ↓reduceDIte]
        by_cases hlt : (findFin bridgePool h hm).val < needColors.length
        · simp [hlt, hbv]
        · simp [hlt]
      | i0_3 =>
        have hbp : (isH02 h || isI03 h) = true := by simp [isI03, hk']
        have hm : h ∈ bridgePool := List.mem_filter.mpr ⟨mem_finRange h, hbp⟩
        rw [hbp, Bool.true_and]
        dsimp only [assign]
        simp only [AtomEdgeKind.isH0Plus, hk', Bool.true_and, hm, ↓reduceDIte]
        by_cases hlt : (findFin bridgePool h hm).val < needColors.length
        · simp [hlt, hbv]
        · simp [hlt]
    rw [h1, ← countP_finRange_getElem _ bridgePool]
    have h2 : (List.finRange bridgePool.length).countP (fun i =>
        if hm : bridgePool[i.val]'i.isLt ∈ bridgePool then
          decide ((findFin bridgePool (bridgePool[i.val]'i.isLt) hm).val < needColors.length)
        else false) =
        (List.finRange bridgePool.length).countP (fun i => decide (i.val < needColors.length)) := by
      apply countP_congr
      intro i _
      have hm := getElem_mem_list bridgePool i.val i.isLt
      have hff := findFin_getElem_of_noDup hnd_bp i hm
      simp only [hm, ↓reduceDIte, hff]
    rw [h2, countP_finRange_lt (by omega), hlen_nc]
  have husedQ_count : ∀ v : Fin 2, usedQ inst assign v = p_3 := by
    intro v
    unfold usedQ
    have h1 : (List.finRange M).countP (fun h =>
        (inst.kind h).isQEdge && inst.inc h v && (assign h).isSome) =
        (List.finRange M).countP (fun h =>
          match inst.kind h with | .qEdge i => firstQ i == some h | _ => false) := by
      apply countP_congr
      intro h _
      have hiv : inst.inc h v = true := by
        match v with | ⟨0, _⟩ => exact (hinc_all h).1 | ⟨1, _⟩ => exact (hinc_all h).2
      cases hk' : inst.kind h with
      | h0_3 => simp [AtomEdgeKind.isQEdge]
      | h0_2 => simp [AtomEdgeKind.isQEdge]
      | i0_3 => simp [AtomEdgeKind.isQEdge]
      | qEdge i =>
        dsimp only [assign]
        simp only [AtomEdgeKind.isQEdge, hk', hiv, Bool.and_self, Bool.true_and]
        cases (firstQ i == some h) <;> rfl
    rw [h1]
    apply Nat.le_antisymm
    · -- ≤ p_3: map `h` (with `kind h = .qEdge i` and `firstQ i = some h`) to `i`
      have hsub : ∀ h : Fin M, (match inst.kind h with | .qEdge i => firstQ i == some h | _ => false) = true →
          ∃ i : Fin k, inst.kind h = .qEdge i ∧ firstQ i = some h := by
        intro h hh
        cases hk' : inst.kind h with
        | qEdge i => rw [hk'] at hh; exact ⟨i, rfl, beq_iff_eq.mp hh⟩
        | h0_3 => rw [hk'] at hh; cases hh
        | h0_2 => rw [hk'] at hh; cases hh
        | i0_3 => rw [hk'] at hh; cases hh
      let dfltC : Fin k := ⟨0, by omega⟩
      apply ag_countP_le_of_inj (List.finRange M) (List.finRange k)
        (fun h => match inst.kind h with | .qEdge i => firstQ i == some h | _ => false)
        hasQ (fun h => match inst.kind h with | .qEdge i => i | _ => dfltC)
        (noDup_finRange M)
      · intro h _ hh
        have ⟨i, hkh, hfq⟩ := hsub h hh
        rw [hkh]
        exact ⟨mem_finRange i, by simp [hasQ, hfq]⟩
      · intro h1 _ h2 _ hh1 hh2 heq
        have ⟨i1, hk1', hf1⟩ := hsub h1 hh1
        have ⟨i2, hk2', hf2⟩ := hsub h2 hh2
        rw [hk1', hk2'] at heq
        subst heq
        rw [hf1] at hf2
        exact Option.some.inj hf2
    · -- ≥ p_3: map `i` (with `hasQ i = true`, `firstQ i = some h`) to `h`
      by_cases hM0 : M = 0
      · subst hM0
        have hp0 : p_3 = 0 := by
          apply countP_eq_zero_of_false
          intro i
          cases hqi : hasQ i
          · rfl
          · cases hf : firstQ i with
            | none => simp [hasQ, hf] at hqi
            | some h => exact Fin.elim0 h
        omega
      · let dfltE : Fin M := ⟨0, by omega⟩
        apply ag_countP_le_of_inj (List.finRange k) (List.finRange M)
          hasQ (fun h => match inst.kind h with | .qEdge i => firstQ i == some h | _ => false)
          (fun i => match firstQ i with | some h => h | none => dfltE)
          (noDup_finRange k)
        · intro i _ hi
          cases hf : firstQ i with
          | none => simp [hasQ, hf] at hi
          | some h =>
            have ⟨_, hp⟩ := findPred_some hf
            cases hk' : inst.kind h with
            | qEdge j =>
              rw [hk'] at hp
              have hji : j = i := beq_iff_eq.mp hp
              subst hji
              exact ⟨mem_finRange h, by simp [hf]⟩
            | h0_3 => rw [hk'] at hp; cases hp
            | h0_2 => rw [hk'] at hp; cases hp
            | i0_3 => rw [hk'] at hp; cases hp
        · intro i1 _ i2 _ hi1 hi2 heq
          cases hf1 : firstQ i1 with
          | none => simp [hasQ, hf1] at hi1
          | some h1 =>
            cases hf2 : firstQ i2 with
            | none => simp [hasQ, hf2] at hi2
            | some h2 =>
              rw [hf1, hf2] at heq
              dsimp only at heq
              subst h2
              have ⟨_, hp1⟩ := findPred_some hf1
              have ⟨_, hp2⟩ := findPred_some hf2
              cases hk' : inst.kind h1 with
              | qEdge j =>
                rw [hk'] at hp1 hp2
                exact (beq_iff_eq.mp hp1).symm.trans (beq_iff_eq.mp hp2)
              | h0_3 => rw [hk'] at hp1; cases hp1
              | h0_2 => rw [hk'] at hp1; cases hp1
              | i0_3 => rw [hk'] at hp1; cases hp1
  have hremQ_len : remQ.length = r31 + r32 := by
    rw [length_filter_eq_countP]
    have hsplit := countP_add_diff isQ (fun h => (assign h).isSome) (List.finRange M)
    have hused0 : (List.finRange M).countP (fun h => isQ h && (assign h).isSome) = p_3 := by
      have h := husedQ_count v0
      unfold usedQ at h
      rw [← h]
      apply countP_congr
      intro h' _
      simp [isQ, (hinc_all h').1]
    have hnot : (List.finRange M).countP (fun h => isQ h && !(assign h).isSome) =
        (List.finRange M).countP (fun h => isQ h && (assign h).isNone) := by
      apply countP_congr
      intro h' _
      cases assign h' <;> rfl
    rw [hused0, hnot] at hsplit
    omega
  have hattach_v0 : attachCount inst assign attach v0 = r31 := by
    unfold attachCount
    have h1 : (List.finRange M).countP (fun h => (inst.kind h).isQEdge && (assign h).isNone && (attach h == some v0)) =
        remQ.countP (fun h => attach h == some v0) := by
      dsimp only [remQ]
      rw [countP_filter_and]
    rw [h1, ← countP_finRange_getElem _ remQ]
    have h2 : (List.finRange remQ.length).countP (fun i => attach (remQ[i.val]'i.isLt) == some v0) =
        (List.finRange remQ.length).countP (fun i => decide (i.val < r31)) := by
      apply countP_congr
      intro i _
      have hm := getElem_mem_list remQ i.val i.isLt
      have hff := findFin_getElem_of_noDup hnd_remQ i hm
      dsimp only [attach]
      simp only [hm, ↓reduceDIte, hff]
      by_cases hlt : i.val < r31
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        cases hb : (some v1 == some v0)
        · rfl
        · exact absurd (Option.some.inj (beq_iff_eq.mp hb)).symm hv01
    rw [h2, countP_finRange_lt (by omega)]
  have hattach_v1 : attachCount inst assign attach v1 = r32 := by
    unfold attachCount
    have h1 : (List.finRange M).countP (fun h => (inst.kind h).isQEdge && (assign h).isNone && (attach h == some v1)) =
        remQ.countP (fun h => attach h == some v1) := by
      dsimp only [remQ]
      rw [countP_filter_and]
    rw [h1, ← countP_finRange_getElem _ remQ]
    have h2 : (List.finRange remQ.length).countP (fun i => attach (remQ[i.val]'i.isLt) == some v1) =
        (List.finRange remQ.length).countP (fun i => !decide (i.val < r31)) := by
      apply countP_congr
      intro i _
      have hm := getElem_mem_list remQ i.val i.isLt
      have hff := findFin_getElem_of_noDup hnd_remQ i hm
      dsimp only [attach]
      simp only [hm, ↓reduceDIte, hff]
      by_cases hlt : i.val < r31
      · simp only [hlt, ↓reduceIte]
        cases hb : (some v0 == some v1)
        · rfl
        · exact absurd (Option.some.inj (beq_iff_eq.mp hb)) hv01
      · simp [hlt]
    rw [h2]
    have hadd := countP_add_compl (fun i : Fin remQ.length => decide (i.val < r31)) (List.finRange remQ.length)
    rw [length_finRange, countP_finRange_lt (by omega)] at hadd
    omega
  -- Assemble the `ChildAtomPlan`.
  refine ⟨{
    assign := assign
    attach := attach
    valid_assign := ?_
    valid_attach := ?_
    connected := ?_
    unused_bound := ?_
  }⟩
  · intro h i a b hEq
    cases hk' : inst.kind h with
    | h0_3 => exact absurd hk' (hno3 h)
    | qEdge j =>
      dsimp only [assign] at hEq
      rw [hk'] at hEq
      cases hfq : (firstQ j == some h)
      · simp [hfq] at hEq
      · simp only [hfq, ↓reduceIte] at hEq
        have ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hEq)
        have ⟨h2a, h2b⟩ := Prod.mk.inj h2
        subst i; subst a; subst b
        exact ⟨hv01, (hinc_all h).1, (hinc_all h).2, fun _ hj' => AtomEdgeKind.qEdge.inj hj'⟩
    | h0_2 =>
      dsimp only [assign] at hEq
      rw [hk'] at hEq
      by_cases hm : h ∈ bridgePool
      · simp only [hm, ↓reduceDIte] at hEq
        by_cases hlt : (findFin bridgePool h hm).val < needColors.length
        · simp only [hlt, ↓reduceDIte] at hEq
          have ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hEq)
          have ⟨h2a, h2b⟩ := Prod.mk.inj h2
          subst i; subst a; subst b
          exact ⟨hv01, (hinc_all h).1, (hinc_all h).2, fun _ hj => by cases hj⟩
        · simp [hlt] at hEq
      · simp [hm] at hEq
    | i0_3 =>
      dsimp only [assign] at hEq
      rw [hk'] at hEq
      by_cases hm : h ∈ bridgePool
      · simp only [hm, ↓reduceDIte] at hEq
        by_cases hlt : (findFin bridgePool h hm).val < needColors.length
        · simp only [hlt, ↓reduceDIte] at hEq
          have ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hEq)
          have ⟨h2a, h2b⟩ := Prod.mk.inj h2
          subst i; subst a; subst b
          exact ⟨hv01, (hinc_all h).1, (hinc_all h).2, fun _ hj => by cases hj⟩
        · simp [hlt] at hEq
      · simp [hm] at hEq
  · intro h j hkj hnone
    have hm : h ∈ remQ := List.mem_filter.mpr ⟨mem_finRange h, by simp [isQ, hkj, AtomEdgeKind.isQEdge, hnone]⟩
    dsimp only [attach]
    simp only [hm, ↓reduceDIte]
    by_cases hlt : (findFin remQ h hm).val < r31
    · exact ⟨v0, by simp [hlt], (hinc_all h).1⟩
    · exact ⟨v1, by simp [hlt], (hinc_all h).2⟩
  · intro i
    have ⟨h, hh⟩ : ∃ h : Fin M, assign h = some (i, v0, v1) := by
      cases hqi : hasQ i
      · have hmem : i ∈ needColors := List.mem_filter.mpr ⟨mem_finRange i, by simp [hqi]⟩
        let idx := findFin needColors i hmem
        have hlt_bp : idx.val < bridgePool.length := by have := idx.isLt; omega
        let h := bridgePool[idx.val]'hlt_bp
        have hm_bp : h ∈ bridgePool := getElem_mem_list bridgePool idx.val hlt_bp
        have hff : findFin bridgePool h hm_bp = ⟨idx.val, hlt_bp⟩ :=
          findFin_getElem_of_noDup hnd_bp ⟨idx.val, hlt_bp⟩ hm_bp
        have hpred := mem_filter_pred (p := fun h => isH02 h || isI03 h) hm_bp
        refine ⟨h, ?_⟩
        dsimp only [assign]
        have hval_ff : (findFin bridgePool h hm_bp).val = idx.val := congrArg Fin.val hff
        have hlt_nc : (findFin bridgePool h hm_bp).val < needColors.length := hval_ff.symm ▸ idx.isLt
        have hget_nc : needColors[(findFin bridgePool h hm_bp).val]'hlt_nc = i := by
          have hcongr : ∀ (p q : Nat) (hp : p < needColors.length) (hq : q < needColors.length),
              p = q → needColors[p]'hp = needColors[q]'hq := by
            intro p q hp hq hpq; subst hpq; rfl
          exact (hcongr _ _ hlt_nc idx.isLt hval_ff).trans (getElem_findFin needColors i hmem)
        cases hk' : inst.kind h with
        | h0_3 => exact absurd hk' (hno3 h)
        | qEdge _ => simp [isH02, isI03, hk'] at hpred
        | h0_2 =>
          simp only [hm_bp, ↓reduceDIte]
          simp only [hlt_nc, ↓reduceDIte, hget_nc]
        | i0_3 =>
          simp only [hm_bp, ↓reduceDIte]
          simp only [hlt_nc, ↓reduceDIte, hget_nc]
      · cases hf : firstQ i with
        | none => simp [hasQ, hf] at hqi
        | some h =>
          have ⟨_, hp⟩ := findPred_some hf
          cases hk' : inst.kind h with
          | qEdge j =>
            rw [hk'] at hp
            have hji : j = i := beq_iff_eq.mp hp
            subst hji
            refine ⟨h, ?_⟩
            dsimp only [assign]
            simp [hk', hf]
          | h0_3 => rw [hk'] at hp; cases hp
          | h0_2 => rw [hk'] at hp; cases hp
          | i0_3 => rw [hk'] at hp; cases hp
    refine ⟨by omega, fun x y => ?_⟩
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ => exact .refl _
    | ⟨0, _⟩, ⟨1, _⟩ => exact .step (⟨h, Or.inl hh⟩) (.refl _)
    | ⟨1, _⟩, ⟨0, _⟩ => exact .step (⟨h, Or.inr hh⟩) (.refl _)
    | ⟨1, _⟩, ⟨1, _⟩ => exact .refl _
  · intro v hdeg
    match v with
    | ⟨0, _⟩ =>
      change inst.vertexDeg v0 = L at hdeg
      change u_01 + trimUsedH0 inst assign v0 + usedQ inst assign v0 +
        attachCount inst assign attach v0 ≤ L - (k - 2)
      rw [htrim_count v0, husedQ_count v0, hattach_v0]
      rw [hdeg_v0] at hdeg
      omega
    | ⟨1, _⟩ =>
      change inst.vertexDeg v1 = L at hdeg
      change u_02 + trimUsedH0 inst assign v1 + usedQ inst assign v1 +
        attachCount inst assign attach v1 ≤ L - (k - 2)
      rw [htrim_count v1, husedQ_count v1, hattach_v1]
      rw [hdeg_v1] at hdeg
      omega

/-! ## 3. Lemma 3.7 Bridge: `ChildAtomSolution` → `ChildAtomPlan` via Balanced Eulerian Orientation -/

/-- **Lemma 3.7 Eulerian Orientation Bridge**:
Converts any `ChildAtomSolution` (with rounded degree bound) into a complete `ChildAtomPlan`
by orienting the unassigned boundary 3-edges `U_ext = Q \ F^*` via `balanced_orientation_loopless`. -/
theorem childAtomPlan_of_solution {k L n' M : Nat} {inst : ChildAtomInstance k L n' M}
    (sol : ChildAtomSolution k L n' M inst) :
    Nonempty (ChildAtomPlan k L n' M inst) := by
  let uExtList : List (Fin M) := (List.finRange M).filter (fun h => (inst.kind h).isQEdge && (sol.assign h).isNone)
  have hnd_uExt : NoDup uExtList := noDup_filter _ (noDup_finRange M)
  let q := uExtList.length
  have hcard2 : ∀ idx : Fin q, setCard (inst.inc (uExtList[idx.val]'idx.isLt)) = 2 := by
    intro idx
    have hm := getElem_mem_list uExtList idx.val idx.isLt
    have hq := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2).1
    have hc := inst.inc_card (uExtList[idx.val]'idx.isLt)
    cases hk' : inst.kind (uExtList[idx.val]'idx.isLt) with
    | qEdge _ => simpa [hk'] using hc
    | h0_3 => simp [AtomEdgeKind.isQEdge, hk'] at hq
    | h0_2 => simp [AtomEdgeKind.isQEdge, hk'] at hq
    | i0_3 => simp [AtomEdgeKind.isQEdge, hk'] at hq
  let H_ext : Multigraph n' q := {
    u := fun idx => (extractTwo (inst.inc (uExtList[idx.val]'idx.isLt)) (hcard2 idx)).1
    v := fun idx => (extractTwo (inst.inc (uExtList[idx.val]'idx.isLt)) (hcard2 idx)).2.1
  }
  have hloopless : ∀ idx : Fin q, H_ext.isLoop idx = false := by
    intro idx
    unfold Multigraph.isLoop
    have hne : H_ext.u idx ≠ H_ext.v idx :=
      (extractTwo (inst.inc (uExtList[idx.val]'idx.isLt)) (hcard2 idx)).2.2.1
    cases hb : (H_ext.u idx == H_ext.v idx)
    · rfl
    · exact absurd (beq_iff_eq.mp hb) hne
  have hinc_ext : ∀ (idx : Fin q) (v : Fin n'),
      isIncident H_ext v idx = inst.inc (uExtList[idx.val]'idx.isLt) v := by
    intro idx v
    have hiff := (extractTwo (inst.inc (uExtList[idx.val]'idx.isLt)) (hcard2 idx)).2.2.2 v
    cases hi : inst.inc (uExtList[idx.val]'idx.isLt) v
    · cases hb : isIncident H_ext v idx
      · rfl
      · unfold isIncident H_ext at hb
        simp only [Bool.or_eq_true, beq_iff_eq] at hb
        have ht : inst.inc (uExtList[idx.val]'idx.isLt) v = true :=
          hiff.mpr (by rcases hb with h1 | h2; exact Or.inl h1.symm; exact Or.inr h2.symm)
        rw [hi] at ht; cases ht
    · unfold isIncident H_ext
      simp only [Bool.or_eq_true, beq_iff_eq]
      rcases hiff.mp hi with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
  have ⟨dir, hdir⟩ := balanced_orientation_loopless H_ext hloopless
  let attach : Fin M → Option (Fin n') := fun h =>
    if hm : h ∈ uExtList then
      let idx := findFin uExtList h hm
      some (if dir idx then H_ext.u idx else H_ext.v idx)
    else
      none
  refine ⟨{
    assign := sol.assign
    attach := attach
    valid_assign := sol.valid
    valid_attach := ?_
    connected := sol.connected
    unused_bound := ?_
  }⟩
  · intro h j hkj hnone
    have hm : h ∈ uExtList := List.mem_filter.mpr ⟨mem_finRange h, by simp [hkj, AtomEdgeKind.isQEdge, hnone]⟩
    let idx := findFin uExtList h hm
    let x := if dir idx then H_ext.u idx else H_ext.v idx
    refine ⟨x, by simp [attach, hm, idx, x], ?_⟩
    have hget : uExtList[idx.val]'idx.isLt = h := getElem_findFin uExtList h hm
    have hincx : isIncident H_ext x idx = true := by
      unfold isIncident
      dsimp only [x]
      cases dir idx <;> simp
    rw [hinc_ext idx x, hget] at hincx
    exact hincx
  · intro v hdeg
    have hattach_eq : attachCount inst sol.assign attach v = orientOutDeg H_ext dir v := by
      unfold attachCount orientOutDeg
      have h1 : (List.finRange M).countP (fun h => (inst.kind h).isQEdge && (sol.assign h).isNone && (attach h == some v)) =
          uExtList.countP (fun h => attach h == some v) := by
        dsimp only [uExtList]
        rw [countP_filter_and]
      rw [h1, ← countP_finRange_getElem _ uExtList]
      apply countP_congr
      intro idx _
      have hm := getElem_mem_list uExtList idx.val idx.isLt
      have hff := findFin_getElem_of_noDup hnd_uExt idx hm
      dsimp only [attach]
      simp only [hm, ↓reduceDIte, hff]
      cases hEq : ((if dir idx then H_ext.u idx else H_ext.v idx) == v)
      · cases hb : (some (if dir idx then H_ext.u idx else H_ext.v idx) == some v)
        · rfl
        · have heq := Option.some.inj (beq_iff_eq.mp hb)
          rw [heq, beq_self_eq_true] at hEq; cases hEq
      · rw [beq_iff_eq.mp hEq]
        exact beq_self_eq_true (some v)
    have hincDeg_eq : incDeg H_ext v = inst.totalQ v - usedQ inst sol.assign v := by
      unfold incDeg
      have h1 : (List.finRange q).countP (isIncident H_ext v) =
          uExtList.countP (fun h => inst.inc h v) := by
        rw [← countP_finRange_getElem (fun h => inst.inc h v) uExtList]
        exact countP_congr _ (fun idx _ => hinc_ext idx v)
      rw [h1]
      dsimp only [uExtList]
      rw [countP_filter_and]
      have hsplit := countP_add_diff (fun h => (inst.kind h).isQEdge && inst.inc h v)
        (fun h => (sol.assign h).isSome) (List.finRange M)
      have hcongr : (List.finRange M).countP (fun h => ((inst.kind h).isQEdge && (sol.assign h).isNone) && inst.inc h v) =
          (List.finRange M).countP (fun h => ((inst.kind h).isQEdge && inst.inc h v) && !(sol.assign h).isSome) := by
        apply countP_congr
        intro h _
        cases (inst.kind h).isQEdge <;> cases inst.inc h v <;> cases sol.assign h <;> rfl
      rw [hcongr]
      change (List.finRange M).countP (fun h => ((inst.kind h).isQEdge && inst.inc h v) && !(sol.assign h).isSome) = _
      change inst.totalQ v = usedQ inst sol.assign v +
        (List.finRange M).countP (fun h => ((inst.kind h).isQEdge && inst.inc h v) && !(sol.assign h).isSome) at hsplit
      omega
    have hbd := sol.tight_bound v hdeg
    have hdir_v := hdir v
    rw [hattach_eq]
    rw [← hincDeg_eq] at hbd
    omega

/-! ## 4. Shared Atom Realization Helpers & Case 1 (Root Atom) Lifting -/

private theorem ag_listSum_swap {α : Type u} {β : Type v} (f : α → β → Nat) :
    ∀ (l1 : List α) (l2 : List β),
      listSum l1 (fun a => listSum l2 (fun b => f a b)) =
      listSum l2 (fun b => listSum l1 (fun a => f a b))
  | [], l2 => by
    simp only [listSum]
    exact (ag_listSum_zero l2).symm
  | a :: t1, l2 => by
    simp only [listSum]
    rw [ag_listSum_swap f t1 l2, ← ag_listSum_add]

private theorem ag_b2n_any_le_listSum {α : Type} (p : α → Bool) (l : List α) :
    b2n (l.any p) ≤ listSum l (fun a => b2n (p a)) :=
  b2n_any_le_listSum p l

private theorem ag_isIncident_of_isLink {n m : Nat} {G : Multigraph n m} {e : Fin m} {x y : Fin n}
    (h : G.isLink e x y) : isIncident G x e = true := by
  unfold isIncident
  cases h with
  | inl h => simp [h.1]
  | inr h => simp [h.2]

private theorem ag_isLink_of_two_incidents {n m : Nat} {G : Multigraph n m} {e : Fin m}
    {x y : Fin n} (hxy : x ≠ y)
    (hx : isIncident G x e = true) (hy : isIncident G y e = true) :
    G.isLink e x y := by
  unfold isIncident at hx hy
  cases Bool.or_eq_true_iff.mp hx with
  | inl hux =>
    have h1 := beq_iff_eq.mp hux
    cases Bool.or_eq_true_iff.mp hy with
    | inl huy => exact absurd (h1.symm.trans (beq_iff_eq.mp huy)) hxy
    | inr hvy => exact Or.inl ⟨h1, beq_iff_eq.mp hvy⟩
  | inr hvx =>
    have h1 := beq_iff_eq.mp hvx
    cases Bool.or_eq_true_iff.mp hy with
    | inl huy => exact Or.inr ⟨beq_iff_eq.mp huy, h1⟩
    | inr hvy => exact absurd (h1.symm.trans (beq_iff_eq.mp hvy)) hxy

private theorem ag_eq_of_incident_isLink {n m : Nat} {G : Multigraph n m} {e : Fin m}
    {a b s : Fin n} (hlink : G.isLink e a b) (hs : isIncident G s e = true) :
    s = a ∨ s = b := by
  unfold isIncident at hs
  cases Bool.or_eq_true_iff.mp hs with
  | inl hu =>
    have h1 := beq_iff_eq.mp hu
    cases hlink with
    | inl h => exact Or.inl (h1.symm.trans h.1)
    | inr h => exact Or.inr (h1.symm.trans h.1)
  | inr hv =>
    have h1 := beq_iff_eq.mp hv
    cases hlink with
    | inl h => exact Or.inr (h1.symm.trans h.2)
    | inr h => exact Or.inl (h1.symm.trans h.2)

private theorem ag_activeAtomEdges_inl_mem {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (h : Fin (activeAtomEdges G S A).length) (e : Fin m)
    (he : (activeAtomEdges G S A)[h.val]'h.isLt = .inl e) :
    setInter A S (G.u e) = true ∧ setInter A S (G.v e) = true := by
  have hm := getElem_mem_list (activeAtomEdges G S A) h.val h.isLt
  rw [he] at hm
  unfold activeAtomEdges at hm
  cases List.mem_append.mp hm with
  | inl hl =>
    rcases List.mem_map.mp hl with ⟨e', he', heq⟩
    have h1 : e' = e := Sum.inl.inj heq
    subst h1
    exact Bool.and_eq_true_iff.mp (List.mem_filter.mp he').2
  | inr hr =>
    rcases List.mem_map.mp hr with ⟨_, _, hcontra⟩
    cases hcontra

private theorem ag_activeAtomEdges_inr_mem {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (h : Fin (activeAtomEdges G S A).length) (w : Fin n)
    (hw : (activeAtomEdges G S A)[h.val]'h.isLt = .inr w) :
    A w = true ∧ S w = false := by
  have hm := getElem_mem_list (activeAtomEdges G S A) h.val h.isLt
  rw [hw] at hm
  unfold activeAtomEdges at hm
  cases List.mem_append.mp hm with
  | inl hl =>
    rcases List.mem_map.mp hl with ⟨_, _, hcontra⟩
    cases hcontra
  | inr hr =>
    rcases List.mem_map.mp hr with ⟨w', hw', heq⟩
    have h1 : w' = w := Sum.inr.inj heq
    subst h1
    have ⟨hAw, hSw'⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hw').2
    exact ⟨hAw, by cases hS : S w' <;> simp_all⟩

private theorem ag_mem_activeAtomEdges_inl {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (e : Fin m) (hu : setInter A S (G.u e) = true) (hv : setInter A S (G.v e) = true) :
    Sum.inl e ∈ activeAtomEdges G S A := by
  unfold activeAtomEdges
  apply List.mem_append.mpr; left
  exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨mem_finRange e, by simp [hu, hv]⟩, rfl⟩

private theorem ag_mem_activeAtomEdges_inr {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (w : Fin n) (hAw : A w = true) (hSw : S w = false) :
    Sum.inr w ∈ activeAtomEdges G S A := by
  unfold activeAtomEdges
  apply List.mem_append.mpr; right
  exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨mem_finRange w, by simp [hAw, hSw]⟩, rfl⟩

/-- **Case 1 (Root Atom) Realization & Lift**:
Lifts any `RootAtomSolution` of `extractRootAtom G S ...` to `HasTightUnusedSteinerPacking G S k L`. -/
theorem rootAtom_packing_lift {k L n m : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hindep : ∀ e : Fin m, S (G.u e) = true ∨ S (G.v e) = true)
    (sol : RootAtomSolution k L (vertsOf S).length (activeAtomEdges G S (fun _ => true)).length
             (extractRootAtom G S hconn hst hindep)) :
    HasTightUnusedSteinerPacking G S k L := by
  let A_all : Fin n → Bool := fun _ => true
  let act := activeAtomEdges G S A_all
  let M := act.length
  let n' := (vertsOf S).length
  let toV : Fin n' → Fin n := fun v => (vertsOf S)[v.val]'v.isLt
  let inst := extractRootAtom G S hconn hst hindep
  have htoV_S : ∀ v : Fin n', S (toV v) = true := fun v =>
    (mem_vertsOf_iff S _).mp (getElem_mem_list (vertsOf S) v.val v.isLt)
  have htoV_inj : ∀ {a b : Fin n'}, toV a = toV b → a = b := fun h =>
    getElem_inj_of_noDup (noDup_vertsOf S) h
  have hnd_act : NoDup act := ag_noDup_activeAtomEdges G S A_all
  -- Define the `k` realized connected subgraphs in `G`.
  let H : Fin k → Subgraph G := fun i => {
    verts := fun x =>
      S x ||
      (List.finRange M).any (fun h =>
        match act[h.val]'h.isLt, sol.assign h with
        | .inr w, some (c, _, _) => (w == x) && (c == i)
        | _, _ => false)
    edges := fun e =>
      (List.finRange M).any (fun h =>
        match act[h.val]'h.isLt, sol.assign h with
        | .inl e', some (c, _, _) => (e' == e) && (c == i)
        | .inr w, some (c, a, b) =>
            (c == i) && (isLinkBool G e w (toV a) || isLinkBool G e w (toV b))
        | _, _ => false)
    u_mem := fun e he => by
      have ⟨h, _, hh⟩ := List.any_eq_true.mp he
      cases hact : act[h.val]'h.isLt with
      | inl e' =>
        rw [hact] at hh
        cases hass : sol.assign h with
        | none => rw [hass] at hh; cases hh
        | some p =>
          rcases p with ⟨c, a, b⟩
          rw [hass] at hh
          have ⟨hee, _⟩ := Bool.and_eq_true_iff.mp hh
          have heq : e' = e := beq_iff_eq.mp hee
          subst e'
          have ⟨hu, _⟩ := ag_activeAtomEdges_inl_mem G S A_all h e hact
          have hSu : S (G.u e) = true := (Bool.and_eq_true_iff.mp hu).2
          simp [hSu]
      | inr w =>
        rw [hact] at hh
        cases hass : sol.assign h with
        | none => rw [hass] at hh; cases hh
        | some p =>
          rcases p with ⟨c, a, b⟩
          rw [hass] at hh
          have ⟨hci, hlnk⟩ := Bool.and_eq_true_iff.mp hh
          have hlink_ab : G.isLink e w (toV a) ∨ G.isLink e w (toV b) := by
            cases Bool.or_eq_true_iff.mp hlnk with
            | inl ha => exact Or.inl ((isLinkBool_iff G e w (toV a)).mp ha)
            | inr hb => exact Or.inr ((isLinkBool_iff G e w (toV b)).mp hb)
          have hmem_w : (List.finRange M).any (fun h' =>
              match act[h'.val]'h'.isLt, sol.assign h' with
              | .inr w', some (c', _, _) => (w' == w) && (c' == i)
              | _, _ => false) = true :=
            List.any_eq_true.mpr ⟨h, mem_finRange h, by rw [hact, hass]; simp [hci]⟩
          rcases hlink_ab with hl | hl <;> cases hl with
          | inl h1 => rw [h1.1]; simp [hmem_w]
          | inr h1 => rw [h1.1]; simp [htoV_S]
    v_mem := fun e he => by
      have ⟨h, _, hh⟩ := List.any_eq_true.mp he
      cases hact : act[h.val]'h.isLt with
      | inl e' =>
        rw [hact] at hh
        cases hass : sol.assign h with
        | none => rw [hass] at hh; cases hh
        | some p =>
          rcases p with ⟨c, a, b⟩
          rw [hass] at hh
          have ⟨hee, _⟩ := Bool.and_eq_true_iff.mp hh
          have heq : e' = e := beq_iff_eq.mp hee
          subst e'
          have ⟨_, hv⟩ := ag_activeAtomEdges_inl_mem G S A_all h e hact
          have hSv : S (G.v e) = true := (Bool.and_eq_true_iff.mp hv).2
          simp [hSv]
      | inr w =>
        rw [hact] at hh
        cases hass : sol.assign h with
        | none => rw [hass] at hh; cases hh
        | some p =>
          rcases p with ⟨c, a, b⟩
          rw [hass] at hh
          have ⟨hci, hlnk⟩ := Bool.and_eq_true_iff.mp hh
          have hlink_ab : G.isLink e w (toV a) ∨ G.isLink e w (toV b) := by
            cases Bool.or_eq_true_iff.mp hlnk with
            | inl ha => exact Or.inl ((isLinkBool_iff G e w (toV a)).mp ha)
            | inr hb => exact Or.inr ((isLinkBool_iff G e w (toV b)).mp hb)
          have hmem_w : (List.finRange M).any (fun h' =>
              match act[h'.val]'h'.isLt, sol.assign h' with
              | .inr w', some (c', _, _) => (w' == w) && (c' == i)
              | _, _ => false) = true :=
            List.any_eq_true.mpr ⟨h, mem_finRange h, by rw [hact, hass]; simp [hci]⟩
          rcases hlink_ab with hl | hl <;> cases hl with
          | inl h1 => rw [h1.2]; simp [htoV_S]
          | inr h1 => rw [h1.2]; simp [hmem_w]
  }
  apply tightPacking_of_edgeDisjoint_connected H
  · -- Connectedness of `H i`
    intro i
    have hS_v : ∀ v : Fin n', (H i).verts (toV v) = true := fun v => by
      simp [H, htoV_S v]
    have hstep_walk : ∀ {a b : Fin n'} {h : Fin M},
        sol.assign h = some (i, a, b) → Nonempty (Walk (H i) (toV a) (toV b)) := by
      intro a b h hass
      have ⟨hab, hinca, hincb⟩ := sol.valid h i a b hass
      cases hact : act[h.val]'h.isLt with
      | inl e =>
        have hia := (extractRootAtom_inc_inl G S hconn hst hindep h e hact a).mp hinca
        have hib := (extractRootAtom_inc_inl G S hconn hst hindep h e hact b).mp hincb
        have hlink : G.isLink e (toV a) (toV b) :=
          ag_isLink_of_two_incidents (fun heq => hab (htoV_inj heq)) hia hib
        have he_H : (H i).edges e = true :=
          List.any_eq_true.mpr ⟨h, mem_finRange h, by rw [hact, hass]; simp⟩
        exact ⟨Walk.cons e he_H hlink (.nil (hS_v b))⟩
      | inr w =>
        have ⟨e1, hl1⟩ := (extractRootAtom_inc_inr G S hconn hst hindep h w hact a).mp hinca
        have ⟨e2, hl2⟩ := (extractRootAtom_inc_inr G S hconn hst hindep h w hact b).mp hincb
        have he1_H : (H i).edges e1 = true :=
          List.any_eq_true.mpr ⟨h, mem_finRange h, by
            rw [hact, hass]; simp [(isLinkBool_iff G e1 w (toV a)).mpr hl1]⟩
        have he2_H : (H i).edges e2 = true :=
          List.any_eq_true.mpr ⟨h, mem_finRange h, by
            rw [hact, hass]; simp [(isLinkBool_iff G e2 w (toV b)).mpr hl2]⟩
        exact ⟨Walk.cons e1 he1_H (isLink_symm hl1)
          (Walk.cons e2 he2_H hl2 (.nil (hS_v b)))⟩
    have hreach : ∀ {a b : Fin n'},
        AdjReach (fun x y => ∃ h : Fin M, sol.assign h = some (i, x, y) ∨ sol.assign h = some (i, y, x)) a b →
        Nonempty (Walk (H i) (toV a) (toV b)) := by
      intro a b hr
      induction hr with
      | refl x => exact ⟨Walk.nil (hS_v x)⟩
      | step hxy _ ih =>
        have ⟨wrest⟩ := ih
        rcases hxy with ⟨h, hl | hr⟩
        · have ⟨ws⟩ := hstep_walk hl
          exact ⟨ws.append wrest⟩
        · have ⟨ws⟩ := hstep_walk hr
          exact ⟨ws.reverse.append wrest⟩
    have hto_S : ∀ x : Fin n, (H i).verts x = true → ∃ a : Fin n', Nonempty (Walk (H i) x (toV a)) := by
      intro x hx
      cases Bool.or_eq_true_iff.mp hx with
      | inl hSx =>
        have hm := (mem_vertsOf_iff S x).mpr hSx
        let a := findFin (vertsOf S) x hm
        have hax : toV a = x := getElem_findFin (vertsOf S) x hm
        exact ⟨a, ⟨by rw [hax]; exact Walk.nil hx⟩⟩
      | inr hw_any =>
        have ⟨h, _, hh⟩ := List.any_eq_true.mp hw_any
        cases hact : act[h.val]'h.isLt with
        | inl _ => rw [hact] at hh; cases hh
        | inr w =>
          rw [hact] at hh
          cases hass : sol.assign h with
          | none => rw [hass] at hh; cases hh
          | some p =>
            rcases p with ⟨c, a, b⟩
            rw [hass] at hh
            have ⟨hwx, hci⟩ := Bool.and_eq_true_iff.mp hh
            have h1 : w = x := beq_iff_eq.mp hwx
            have h2 : c = i := beq_iff_eq.mp hci
            subst w; subst c
            have ⟨_, hinca, _⟩ := sol.valid h i a b hass
            have ⟨e1, hl1⟩ := (extractRootAtom_inc_inr G S hconn hst hindep h x hact a).mp hinca
            have he1_H : (H i).edges e1 = true :=
              List.any_eq_true.mpr ⟨h, mem_finRange h, by
                rw [hact, hass]; simp [(isLinkBool_iff G e1 x (toV a)).mpr hl1]⟩
            exact ⟨a, ⟨Walk.cons e1 he1_H hl1 (.nil (hS_v a))⟩⟩
    have ⟨hn'_pos, hconn_i⟩ := sol.connected i
    refine ⟨⟨toV ⟨0, hn'_pos⟩, hS_v ⟨0, hn'_pos⟩⟩, ?_⟩
    intro x y hx hy
    have ⟨ax, ⟨wx⟩⟩ := hto_S x hx
    have ⟨ay, ⟨wy⟩⟩ := hto_S y hy
    have ⟨wxy⟩ := hreach (hconn_i ax ay)
    exact ⟨wx.append (wxy.append wy.reverse)⟩
  · -- Terminal containment
    intro i s hs
    simp [H, hs]
  · -- Pairwise edge-disjointness
    intro i j hij e hei
    cases hej : (H j).edges e
    · rfl
    · exfalso
      have ⟨h1, _, hh1⟩ := List.any_eq_true.mp hei
      have ⟨h2, _, hh2⟩ := List.any_eq_true.mp hej
      cases hact1 : act[h1.val]'h1.isLt with
      | inl e1 =>
        rw [hact1] at hh1
        cases hass1 : sol.assign h1 with
        | none => rw [hass1] at hh1; cases hh1
        | some p1 =>
          rcases p1 with ⟨c1, a1, b1⟩
          rw [hass1] at hh1
          have ⟨he1e, hc1i⟩ := Bool.and_eq_true_iff.mp hh1
          have h1e : e1 = e := beq_iff_eq.mp he1e
          have hc1 : c1 = i := beq_iff_eq.mp hc1i
          subst e1; subst c1
          cases hact2 : act[h2.val]'h2.isLt with
          | inl e2 =>
            rw [hact2] at hh2
            cases hass2 : sol.assign h2 with
            | none => rw [hass2] at hh2; cases hh2
            | some p2 =>
              rcases p2 with ⟨c2, a2, b2⟩
              rw [hass2] at hh2
              have ⟨he2e, hc2j⟩ := Bool.and_eq_true_iff.mp hh2
              have h2e : e2 = e := beq_iff_eq.mp he2e
              have hc2 : c2 = j := beq_iff_eq.mp hc2j
              subst e2; subst c2
              have hh_eq : h1 = h2 := getElem_inj_of_noDup hnd_act (hact1.trans hact2.symm)
              subst h2
              rw [hass1] at hass2
              have := (Prod.mk.inj (Option.some.inj hass2)).1
              exact hij this
          | inr w2 =>
            rw [hact2] at hh2
            cases hass2 : sol.assign h2 with
            | none => rw [hass2] at hh2; cases hh2
            | some p2 =>
              rcases p2 with ⟨c2, a2, b2⟩
              rw [hass2] at hh2
              have ⟨_, hlnk⟩ := Bool.and_eq_true_iff.mp hh2
              have ⟨hu, hv⟩ := ag_activeAtomEdges_inl_mem G S A_all h1 e hact1
              have hSu := (Bool.and_eq_true_iff.mp hu).2
              have hSv := (Bool.and_eq_true_iff.mp hv).2
              have hSw2 := (ag_activeAtomEdges_inr_mem G S A_all h2 w2 hact2).2
              have hincw : isIncident G w2 e = true := by
                cases Bool.or_eq_true_iff.mp hlnk with
                | inl ha => exact ag_isIncident_of_isLink ((isLinkBool_iff _ _ _ _).mp ha)
                | inr hb => exact ag_isIncident_of_isLink ((isLinkBool_iff _ _ _ _).mp hb)
              unfold isIncident at hincw
              cases Bool.or_eq_true_iff.mp hincw with
              | inl h => rw [beq_iff_eq.mp h, hSw2] at hSu; cases hSu
              | inr h => rw [beq_iff_eq.mp h, hSw2] at hSv; cases hSv
      | inr w1 =>
        rw [hact1] at hh1
        cases hass1 : sol.assign h1 with
        | none => rw [hass1] at hh1; cases hh1
        | some p1 =>
          rcases p1 with ⟨c1, a1, b1⟩
          rw [hass1] at hh1
          have ⟨hc1i, hlnk1⟩ := Bool.and_eq_true_iff.mp hh1
          have hc1 : c1 = i := beq_iff_eq.mp hc1i
          subst hc1
          have hSw1 := (ag_activeAtomEdges_inr_mem G S A_all h1 w1 hact1).2
          cases hact2 : act[h2.val]'h2.isLt with
          | inl e2 =>
            rw [hact2] at hh2
            cases hass2 : sol.assign h2 with
            | none => rw [hass2] at hh2; cases hh2
            | some p2 =>
              rcases p2 with ⟨c2, a2, b2⟩
              rw [hass2] at hh2
              have ⟨he2e, _⟩ := Bool.and_eq_true_iff.mp hh2
              have h2e : e2 = e := beq_iff_eq.mp he2e
              subst e2
              have ⟨hu, hv⟩ := ag_activeAtomEdges_inl_mem G S A_all h2 e hact2
              have hSu := (Bool.and_eq_true_iff.mp hu).2
              have hSv := (Bool.and_eq_true_iff.mp hv).2
              have hincw : isIncident G w1 e = true := by
                cases Bool.or_eq_true_iff.mp hlnk1 with
                | inl ha => exact ag_isIncident_of_isLink ((isLinkBool_iff _ _ _ _).mp ha)
                | inr hb => exact ag_isIncident_of_isLink ((isLinkBool_iff _ _ _ _).mp hb)
              unfold isIncident at hincw
              cases Bool.or_eq_true_iff.mp hincw with
              | inl h => rw [beq_iff_eq.mp h, hSw1] at hSu; cases hSu
              | inr h => rw [beq_iff_eq.mp h, hSw1] at hSv; cases hSv
          | inr w2 =>
            rw [hact2] at hh2
            cases hass2 : sol.assign h2 with
            | none => rw [hass2] at hh2; cases hh2
            | some p2 =>
              rcases p2 with ⟨c2, a2, b2⟩
              rw [hass2] at hh2
              have ⟨hc2j, hlnk2⟩ := Bool.and_eq_true_iff.mp hh2
              have hc2 : c2 = j := beq_iff_eq.mp hc2j
              subst hc2
              have hSw2 := (ag_activeAtomEdges_inr_mem G S A_all h2 w2 hact2).2
              have ⟨x1, hSx1, hl1⟩ : ∃ x1, S x1 = true ∧ G.isLink e w1 x1 := by
                cases Bool.or_eq_true_iff.mp hlnk1 with
                | inl ha => exact ⟨toV a1, htoV_S a1, (isLinkBool_iff _ _ _ _).mp ha⟩
                | inr hb => exact ⟨toV b1, htoV_S b1, (isLinkBool_iff _ _ _ _).mp hb⟩
              have ⟨x2, hSx2, hl2⟩ : ∃ x2, S x2 = true ∧ G.isLink e w2 x2 := by
                cases Bool.or_eq_true_iff.mp hlnk2 with
                | inl ha => exact ⟨toV a2, htoV_S a2, (isLinkBool_iff _ _ _ _).mp ha⟩
                | inr hb => exact ⟨toV b2, htoV_S b2, (isLinkBool_iff _ _ _ _).mp hb⟩
              have hw_eq : w1 = w2 := by
                cases isLink_eq_pairs hl1 hl2 with
                | inl h => exact h.1
                | inr h => rw [h.1, hSx2] at hSw1; cases hSw1
              subst hw_eq
              have hh_eq : h1 = h2 := getElem_inj_of_noDup hnd_act (hact1.trans hact2.symm)
              subst hh_eq
              rw [hass1] at hass2
              exact hij (Prod.mk.inj (Option.some.inj hass2)).1
  · -- `TightUnusedAt G S L H`
    intro s hSs hdeg_s
    let v : Fin n' := findFin (vertsOf S) s ((mem_vertsOf_iff S s).mpr hSs)
    have hv_eq : toV v = s := getElem_findFin (vertsOf S) s ((mem_vertsOf_iff S s).mpr hSs)
    have hv_eq_raw : (vertsOf S)[v.val]'v.isLt = s := hv_eq
    have hsplit_s := countP_add_diff (G.crosses (fun x => x == s))
      (fun e => (List.finRange k).any (fun i => (H i).edges e)) (List.finRange m)
    change cutDeg G s = _ + _ at hsplit_s
    -- Handle degenerate `M = 0` separately (contradicts `hst.connected` and `3 ≤ setCard S`).
    by_cases hM0 : M = 0
    · exfalso
      have hcut0 : G.cutSize (fun x => x == s) = 0 := by
        change cutDeg G s = 0
        rw [cutDeg_eq_incDeg_of_loopless hst.loopless s]
        apply countP_eq_zero_of_false
        intro e
        cases hi : isIncident G s e
        · rfl
        · exfalso
          let y := otherEndpoint G s e
          have hl := isLink_otherEndpoint hi
          cases hSy : S y
          · have hm : Sum.inr y ∈ act := ag_mem_activeAtomEdges_inr G S A_all y rfl hSy
            have ⟨h, _⟩ := exists_fin_getElem_of_mem hm
            have := h.isLt; omega
          · have hSu : S (G.u e) = true := by
              cases hl with | inl h => exact h.1.symm ▸ hSs | inr h => exact h.1.symm ▸ hSy
            have hSv : S (G.v e) = true := by
              cases hl with | inl h => exact h.2.symm ▸ hSy | inr h => exact h.2.symm ▸ hSs
            have hm : Sum.inl e ∈ act :=
              ag_mem_activeAtomEdges_inl G S A_all e (by simp [setInter, A_all, hSu]) (by simp [setInter, A_all, hSv])
            have ⟨h, _⟩ := exists_fin_getElem_of_mem hm
            have := h.isLt; omega
      have ⟨x1, x2, hx12, _, _⟩ := (setCard_ge_two_iff S).mp (by have := hst.three_le_S; omega)
      have hcompl_ne : NonemptySet (setCompl (fun x => x == s)) := by
        by_cases h1 : x1 = s
        · exact ⟨x2, by
            have hne : x2 ≠ s := fun h2 => hx12 (h1.trans h2.symm)
            unfold setCompl; dsimp only
            cases hb : (x2 == s)
            · rfl
            · exact absurd (beq_iff_eq.mp hb) hne⟩
        · exact ⟨x1, by
            unfold setCompl; dsimp only
            cases hb : (x1 == s)
            · rfl
            · exact absurd (beq_iff_eq.mp hb) h1⟩
      have hpos := hst.connected (fun x => x == s) ⟨s, beq_self_eq_true s⟩ hcompl_ne
      omega
    · let dfltH : Fin M := ⟨0, by omega⟩
      let edgeToH : Fin m → Fin M := fun e =>
        if hi : isIncident G s e = true then
          let y := otherEndpoint G s e
          if hSy : S y = true then
            have hl := isLink_otherEndpoint hi
            have hSu : setInter A_all S (G.u e) = true := by
              cases hl with
              | inl h => rw [h.1]; simp [setInter, A_all, hSs]
              | inr h => rw [h.1]; simp only [setInter, A_all, Bool.true_and]; exact hSy
            have hSv : setInter A_all S (G.v e) = true := by
              cases hl with
              | inl h => rw [h.2]; simp only [setInter, A_all, Bool.true_and]; exact hSy
              | inr h => rw [h.2]; simp [setInter, A_all, hSs]
            findFin act (.inl e) (ag_mem_activeAtomEdges_inl G S A_all e hSu hSv)
          else
            have hSyf : S y = false := by cases h : S y <;> simp_all
            findFin act (.inr y) (ag_mem_activeAtomEdges_inr G S A_all y rfl hSyf)
        else
          dfltH
      have hedgeToH_spec : ∀ (e : Fin m) (hi : isIncident G s e = true),
          let y := otherEndpoint G s e
          (S y = true → act[(edgeToH e).val]'(edgeToH e).isLt = .inl e) ∧
          (S y = false → act[(edgeToH e).val]'(edgeToH e).isLt = .inr y) := by
        intro e hi
        dsimp only [edgeToH]
        simp only [hi, ↓reduceDIte]
        constructor
        · intro hSy
          simp only [hSy, ↓reduceDIte]
          exact getElem_findFin act (.inl e) _
        · intro hSy
          have hnf : ¬ (S (otherEndpoint G s e) = true) := by rw [hSy]; simp
          simp only [hnf]
          exact getElem_findFin act (.inr (otherEndpoint G s e)) _
      have hedgeToH_inj : ∀ (e1 e2 : Fin m),
          isIncident G s e1 = true → isIncident G s e2 = true →
          edgeToH e1 = edgeToH e2 → e1 = e2 := by
        intro e1 e2 hi1 hi2 heq
        have hact_eq : act[(edgeToH e1).val]'(edgeToH e1).isLt =
            act[(edgeToH e2).val]'(edgeToH e2).isLt := by rw [heq]
        cases hS1 : S (otherEndpoint G s e1) <;> cases hS2 : S (otherEndpoint G s e2)
        · rw [(hedgeToH_spec e1 hi1).2 hS1, (hedgeToH_spec e2 hi2).2 hS2] at hact_eq
          have hy_eq : otherEndpoint G s e1 = otherEndpoint G s e2 := Sum.inr.inj hact_eq
          apply Classical.byContradiction
          intro hne
          have hl1 := isLink_symm (isLink_otherEndpoint hi1)
          have hl2 := isLink_symm (isLink_otherEndpoint hi2)
          rw [← hy_eq] at hl2
          exact hst.distNeighbors (otherEndpoint G s e1) hS1 e1 e2 s s hne hl1 hl2 rfl
        · rw [(hedgeToH_spec e1 hi1).2 hS1, (hedgeToH_spec e2 hi2).1 hS2] at hact_eq
          cases hact_eq
        · rw [(hedgeToH_spec e1 hi1).1 hS1, (hedgeToH_spec e2 hi2).2 hS2] at hact_eq
          cases hact_eq
        · rw [(hedgeToH_spec e1 hi1).1 hS1, (hedgeToH_spec e2 hi2).1 hS2] at hact_eq
          exact Sum.inl.inj hact_eq
      -- Step A: Prove `(List.finRange M).countP (fun h => inst.inc h v) = L`.
      have hdeg_inst_ge : L ≤ (List.finRange M).countP (fun h => inst.inc h v) := by
        have hge : cutDeg G s ≤ (List.finRange M).countP (fun h => inst.inc h v) := by
          rw [cutDeg_eq_incDeg_of_loopless hst.loopless s]
          apply ag_countP_le_of_inj (List.finRange m) (List.finRange M)
            (isIncident G s) (fun h => inst.inc h v) edgeToH (noDup_finRange m)
          · intro e _ hi
            refine ⟨mem_finRange _, ?_⟩
            cases hSy : S (otherEndpoint G s e)
            · have ha := (hedgeToH_spec e hi).2 hSy
              exact (extractRootAtom_inc_inr G S hconn hst hindep (edgeToH e) (otherEndpoint G s e) ha v).mpr
                ⟨e, by rw [hv_eq_raw]; exact isLink_symm (isLink_otherEndpoint hi)⟩
            · have ha := (hedgeToH_spec e hi).1 hSy
              exact (extractRootAtom_inc_inl G S hconn hst hindep (edgeToH e) e ha v).mpr
                (by rw [hv_eq_raw]; exact hi)
          · intro e1 _ e2 _ hi1 hi2 heq
            exact hedgeToH_inj e1 e2 hi1 hi2 heq
        omega
      have hdeg_inst_le : (List.finRange M).countP (fun h => inst.inc h v) ≤ L := by
        by_cases hm0 : m = 0
        · subst hm0
          have h0 : (List.finRange M).countP (fun h => inst.inc h v) = 0 := by
            apply countP_eq_zero_of_false
            intro h
            cases hinc : inst.inc h v
            · rfl
            · exfalso
              cases hact : act[h.val]'h.isLt with
              | inl e => exact Fin.elim0 e
              | inr w =>
                rcases (extractRootAtom_inc_inr G S hconn hst hindep h w hact v).mp hinc with ⟨e, _⟩
                exact Fin.elim0 e
          omega
        · have hle : (List.finRange M).countP (fun h => inst.inc h v) ≤ cutDeg G s := by
            rw [cutDeg_eq_incDeg_of_loopless hst.loopless s]
            let dfltE : Fin m := ⟨0, by omega⟩
            let hToEdge : Fin M → Fin m := fun h =>
              match act[h.val]'h.isLt with
              | .inl e => e
              | .inr w =>
                match findPred (fun e => isLinkBool G e w s) (List.finRange m) with
                | some e => e
                | none => dfltE
            apply ag_countP_le_of_inj (List.finRange M) (List.finRange m)
              (fun h => inst.inc h v) (isIncident G s) hToEdge (noDup_finRange M)
            · intro h _ hinc
              refine ⟨mem_finRange _, ?_⟩
              dsimp only [hToEdge]
              cases hact : act[h.val]'h.isLt with
              | inl e =>
                have hi := (extractRootAtom_inc_inl G S hconn hst hindep h e hact v).mp hinc
                rwa [hv_eq_raw] at hi
              | inr w =>
                dsimp only
                rcases (extractRootAtom_inc_inr G S hconn hst hindep h w hact v).mp hinc with ⟨e0, hl0⟩
                rw [hv_eq_raw] at hl0
                cases hf : findPred (fun e => isLinkBool G e w s) (List.finRange m) with
                | none =>
                  have hcontra := findPred_none hf e0 (mem_finRange e0)
                  have ht := (isLinkBool_iff G e0 w s).mpr hl0
                  rw [hcontra] at ht; cases ht
                | some e =>
                  dsimp only
                  have hp := (findPred_some hf).2
                  exact ag_isIncident_of_isLink (isLink_symm ((isLinkBool_iff G e w s).mp hp))
            · intro h1 _ h2 _ hinc1 hinc2 heq
              have hspec : ∀ h, inst.inc h v = true →
                  (∀ e, act[h.val]'h.isLt = .inl e → hToEdge h = e ∧ S (G.u e) = true ∧ S (G.v e) = true) ∧
                  (∀ w, act[h.val]'h.isLt = .inr w → G.isLink (hToEdge h) w s ∧ S w = false) := by
                intro h hinc
                constructor
                · intro e hact
                  have hmem_e := ag_activeAtomEdges_inl_mem G S A_all h e hact
                  exact ⟨by dsimp only [hToEdge]; rw [hact],
                    (Bool.and_eq_true_iff.mp hmem_e.1).2, (Bool.and_eq_true_iff.mp hmem_e.2).2⟩
                · intro w hact
                  have hSw := (ag_activeAtomEdges_inr_mem G S A_all h w hact).2
                  rcases (extractRootAtom_inc_inr G S hconn hst hindep h w hact v).mp hinc with ⟨e0, hl0⟩
                  rw [hv_eq_raw] at hl0
                  dsimp only [hToEdge]
                  rw [hact]
                  dsimp only
                  cases hf : findPred (fun e => isLinkBool G e w s) (List.finRange m) with
                  | none =>
                    have hcontra := findPred_none hf e0 (mem_finRange e0)
                    have ht := (isLinkBool_iff G e0 w s).mpr hl0
                    rw [hcontra] at ht; cases ht
                  | some e =>
                    dsimp only
                    have hp := (findPred_some hf).2
                    exact ⟨(isLinkBool_iff G e w s).mp hp, hSw⟩
              cases hact1 : act[h1.val]'h1.isLt with
              | inl e1 =>
                have h1s := (hspec h1 hinc1).1 e1 hact1
                have he1 := h1s.1; have hSu1 := h1s.2.1; have hSv1 := h1s.2.2
                cases hact2 : act[h2.val]'h2.isLt with
                | inl e2 =>
                  have he2 := ((hspec h2 hinc2).1 e2 hact2).1
                  have he12 : e1 = e2 := he1.symm.trans (heq.trans he2)
                  rw [he12] at hact1
                  exact getElem_inj_of_noDup hnd_act (hact1.trans hact2.symm)
                | inr w2 =>
                  have h2s := (hspec h2 hinc2).2 w2 hact2
                  have hl2 := h2s.1; have hSw2 := h2s.2
                  rw [← heq, he1] at hl2
                  cases hl2 with
                  | inl h => rw [h.1, hSw2] at hSu1; cases hSu1
                  | inr h => rw [h.2, hSw2] at hSv1; cases hSv1
              | inr w1 =>
                have h1s := (hspec h1 hinc1).2 w1 hact1
                have hl1 := h1s.1; have hSw1 := h1s.2
                cases hact2 : act[h2.val]'h2.isLt with
                | inl e2 =>
                  have h2s := (hspec h2 hinc2).1 e2 hact2
                  have he2 := h2s.1; have hSu2 := h2s.2.1; have hSv2 := h2s.2.2
                  rw [heq, he2] at hl1
                  cases hl1 with
                  | inl h => rw [h.1, hSw1] at hSu2; cases hSu2
                  | inr h => rw [h.2, hSw1] at hSv2; cases hSv2
                | inr w2 =>
                  have hl2 := ((hspec h2 hinc2).2 w2 hact2).1
                  rw [heq] at hl1
                  have hw_eq : w1 = w2 := by
                    cases isLink_eq_pairs hl1 hl2 with
                    | inl h => exact h.1
                    | inr h => rw [h.1, hSs] at hSw1; cases hSw1
                  subst w1
                  exact getElem_inj_of_noDup hnd_act (hact1.trans hact2.symm)
          omega
      have hdeg_inst_eq : (List.finRange M).countP (fun h => inst.inc h v) = L := by omega
      -- Step B: Bound used edges at `s` by `sol.tight_bound v`.
      let pAssignV : Fin M → Bool := fun h =>
        match sol.assign h with
        | some (_, a, b) => (a == v) || (b == v)
        | none => false
      have hused_le : (List.finRange m).countP
          (fun e => G.crosses (fun x => x == s) e && (List.finRange k).any (fun i => (H i).edges e)) ≤
          (List.finRange M).countP pAssignV := by
        apply ag_countP_le_of_inj (List.finRange m) (List.finRange M) _ pAssignV edgeToH (noDup_finRange m)
        · intro e _ he
          have ⟨hcr, hany⟩ := Bool.and_eq_true_iff.mp he
          have hi : isIncident G s e = true := ((crosses_singleton_true_iff G s e).mp hcr).1
          have ⟨i, _, hHi⟩ := List.any_eq_true.mp hany
          have ⟨h', _, hh'⟩ := List.any_eq_true.mp hHi
          refine ⟨mem_finRange _, ?_⟩
          dsimp only [pAssignV]
          cases hSy : S (otherEndpoint G s e)
          · have ha := (hedgeToH_spec e hi).2 hSy
            cases hact' : act[h'.val]'h'.isLt with
            | inl e' =>
              rw [hact'] at hh'
              cases hass' : sol.assign h' with
              | none => rw [hass'] at hh'; cases hh'
              | some p =>
                rcases p with ⟨c, a, b⟩
                rw [hass'] at hh'
                have heq : e' = e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh').1
                subst e'
                have ⟨hu, hv⟩ := ag_activeAtomEdges_inl_mem G S A_all h' e hact'
                have hl := isLink_otherEndpoint hi
                cases hl with
                | inl h1 => have := (Bool.and_eq_true_iff.mp hv).2; rw [h1.2, hSy] at this; cases this
                | inr h1 => have := (Bool.and_eq_true_iff.mp hu).2; rw [h1.1, hSy] at this; cases this
            | inr w' =>
              rw [hact'] at hh'
              cases hass' : sol.assign h' with
              | none => rw [hass'] at hh'; cases hh'
              | some p =>
                rcases p with ⟨c, a, b⟩
                rw [hass'] at hh'
                have ⟨_, hlnk⟩ := Bool.and_eq_true_iff.mp hh'
                have hSw' := (ag_activeAtomEdges_inr_mem G S A_all h' w' hact').2
                have hl_e := isLink_otherEndpoint hi
                have hmatch : G.isLink e w' (toV a) ∨ G.isLink e w' (toV b) := by
                  cases Bool.or_eq_true_iff.mp hlnk with
                  | inl h1 => exact Or.inl ((isLinkBool_iff _ _ _ _).mp h1)
                  | inr h1 => exact Or.inr ((isLinkBool_iff _ _ _ _).mp h1)
                have ⟨x, hSx, hl_x, hx_ab⟩ : ∃ x, S x = true ∧ G.isLink e w' x ∧ (x = toV a ∨ x = toV b) := by
                  rcases hmatch with h1 | h1
                  · exact ⟨toV a, htoV_S a, h1, Or.inl rfl⟩
                  · exact ⟨toV b, htoV_S b, h1, Or.inr rfl⟩
                have hpair : w' = otherEndpoint G s e ∧ x = s := by
                  cases isLink_eq_pairs hl_x hl_e with
                  | inl h1 => rw [h1.1, hSs] at hSw'; cases hSw'
                  | inr h1 => exact ⟨h1.1, h1.2⟩
                have hh_eq : edgeToH e = h' := getElem_inj_of_noDup hnd_act (ha.trans (hpair.1 ▸ hact').symm)
                rw [hh_eq, hass']
                rcases hx_ab with rfl | rfl
                · have hav : a = v := htoV_inj (hpair.2.trans hv_eq.symm)
                  simp [hav]
                · have hbv : b = v := htoV_inj (hpair.2.trans hv_eq.symm)
                  simp [hbv]
          · have ha := (hedgeToH_spec e hi).1 hSy
            cases hact' : act[h'.val]'h'.isLt with
            | inl e' =>
              rw [hact'] at hh'
              cases hass' : sol.assign h' with
              | none => rw [hass'] at hh'; cases hh'
              | some p =>
                rcases p with ⟨c, a, b⟩
                rw [hass'] at hh'
                have heq : e' = e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh').1
                subst e'
                have hh_eq : edgeToH e = h' := getElem_inj_of_noDup hnd_act (ha.trans hact'.symm)
                rw [hh_eq, hass']
                have hval := sol.valid h' c a b hass'
                have hab := hval.1
                have hinca := hval.2.1
                have hincb := hval.2.2
                have hia := (extractRootAtom_inc_inl G S hconn hst hindep h' e hact' a).mp hinca
                have hib := (extractRootAtom_inc_inl G S hconn hst hindep h' e hact' b).mp hincb
                have hl_ab := ag_isLink_of_two_incidents (fun h => hab (htoV_inj h)) hia hib
                cases ag_eq_of_incident_isLink hl_ab hi with
                | inl h1 => have hav : a = v := htoV_inj (h1.symm.trans hv_eq.symm); simp [hav]
                | inr h1 => have hbv : b = v := htoV_inj (h1.symm.trans hv_eq.symm); simp [hbv]
            | inr w' =>
              rw [hact'] at hh'
              cases hass' : sol.assign h' with
              | none => rw [hass'] at hh'; cases hh'
              | some p =>
                rcases p with ⟨c, a, b⟩
                rw [hass'] at hh'
                have ⟨_, hlnk⟩ := Bool.and_eq_true_iff.mp hh'
                have hSw' := (ag_activeAtomEdges_inr_mem G S A_all h' w' hact').2
                have hincw : isIncident G w' e = true := by
                  cases Bool.or_eq_true_iff.mp hlnk with
                  | inl h1 => exact ag_isIncident_of_isLink ((isLinkBool_iff _ _ _ _).mp h1)
                  | inr h1 => exact ag_isIncident_of_isLink ((isLinkBool_iff _ _ _ _).mp h1)
                cases ag_eq_of_incident_isLink (isLink_otherEndpoint hi) hincw with
                | inl h1 => rw [h1, hSs] at hSw'; cases hSw'
                | inr h1 => rw [h1, hSy] at hSw'; cases hSw'
        · intro e1 _ e2 _ he1 he2 heq
          have hi1 := ((crosses_singleton_true_iff G s e1).mp (Bool.and_eq_true_iff.mp he1).1).1
          have hi2 := ((crosses_singleton_true_iff G s e2).mp (Bool.and_eq_true_iff.mp he2).1).1
          exact hedgeToH_inj e1 e2 hi1 hi2 heq
      have hbd : (List.finRange M).countP pAssignV ≤ L - (k - 2) := by
        refine Nat.le_trans (Nat.le_of_eq ?_) (sol.tight_bound v hdeg_inst_eq)
        apply countP_congr
        intro h _
        dsimp only [pAssignV]
        cases sol.assign h <;> rfl
      have hk_le_L : k ≤ L := by
        have hn'_ge3 : 3 ≤ n' := by
          dsimp only [n']
          rw [inducedSubgraph_verts_eq]
          exact hst.three_le_S
        have ⟨v2, hv2_ne⟩ : ∃ v2 : Fin n', v2 ≠ v := by
          by_cases hv0 : v.val = 0
          · refine ⟨⟨1, by omega⟩, fun heq => by have hval : (1 : Nat) = v.val := congrArg Fin.val heq; omega⟩
          · refine ⟨⟨0, by omega⟩, fun heq => by have hval : (0 : Nat) = v.val := congrArg Fin.val heq; omega⟩
        have hcolor_edge : ∀ i : Fin k, ∃ h : Fin M,
            inst.inc h v = true ∧ ∃ a b : Fin n', sol.assign h = some (i, a, b) := by
          intro i
          have hreach := (sol.connected i).2 v v2
          cases hreach with
          | refl => exact absurd rfl hv2_ne.symm
          | step hstep _ =>
            rcases hstep with ⟨h, hl | hr⟩
            · have hval := sol.valid h i _ _ hl
              exact ⟨h, hval.2.1, _, _, hl⟩
            · have hval := sol.valid h i _ _ hr
              exact ⟨h, hval.2.2, _, _, hr⟩
        let pickH : Fin k → Fin M := fun i => Classical.choose (hcolor_edge i)
        have hpick_spec : ∀ i : Fin k,
            inst.inc (pickH i) v = true ∧ ∃ a b : Fin n', sol.assign (pickH i) = some (i, a, b) :=
          fun i => Classical.choose_spec (hcolor_edge i)
        have hle : (List.finRange k).countP (fun _ => true) ≤
            (List.finRange M).countP (fun h => inst.inc h v) := by
          apply ag_countP_le_of_inj (List.finRange k) (List.finRange M)
            (fun _ => true) (fun h => inst.inc h v) pickH (noDup_finRange k)
          · intro i _ _
            exact ⟨mem_finRange (pickH i), (hpick_spec i).1⟩
          · intro i1 _ i2 _ _ _ heq
            cases (hpick_spec i1).2 with
            | intro a1 h1' =>
              cases h1' with
              | intro b1 ha1 =>
                cases (hpick_spec i2).2 with
                | intro a2 h2' =>
                  cases h2' with
                  | intro b2 ha2 =>
                    rw [heq] at ha1
                    rw [ha1] at ha2
                    exact (Prod.mk.inj (Option.some.inj ha2)).1
        rw [countP_eq_length_of_true _ (fun _ => rfl), length_finRange, hdeg_inst_eq] at hle
        exact hle
      omega

/-! ## 5. Unified Single-Shore Splicing & Gluing (`gluing_of_childAtomPlan`, `n' ≥ 2`) -/

/-- Splice a tree `T_B` in `G / A` with an internal subgraph `J ⊆ G[A]` spanning `V_A(F)`. -/
private def ag_spliceSubgraph {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (T_B : Subgraph (contractShore G A)) (J : Subgraph G)
    (hJ_in_A : ∀ e : Fin m, J.edges e = true → A (G.u e) = true ∧ A (G.v e) = true)
    (hJ_VA : ∀ e : Fin m, cutEdgesOfTree G A T_B e = true →
      ∀ v : Fin n, A v = true → isIncident G v e = true → J.verts v = true) :
    Subgraph G where
  verts := fun v => if A v then J.verts v else T_B.verts (contractProj A v)
  edges := fun e =>
    J.edges e ||
    (List.finRange (contractEdges G A).length).any (fun i =>
      (contractEdgeMap G A i == e) && T_B.edges i)
  u_mem := fun e he => by
    cases Bool.or_eq_true_iff.mp he with
    | inl hJe =>
      have hAu := (hJ_in_A e hJe).1
      simp only [hAu, ↓reduceIte]
      exact J.u_mem e hJe
    | inr hBe =>
      have ⟨i, _, hi⟩ := List.any_eq_true.mp hBe
      have ⟨heq_b, hTi⟩ := Bool.and_eq_true_iff.mp hi
      have heq : contractEdgeMap G A i = e := beq_iff_eq.mp heq_b
      cases hAu : A (G.u e)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hu := T_B.u_mem i hTi
        change T_B.verts (contractProj A (G.u (contractEdgeMap G A i))) = true at hu
        rwa [heq] at hu
      · simp only [↓reduceIte]
        have hnotboth := contractEdgeMap_mem G A i
        rw [heq, hAu] at hnotboth
        have hAv : A (G.v e) = false := by cases h : A (G.v e) <;> simp_all
        have hcr : G.crosses A e = true := by simp [Multigraph.crosses, hAu, hAv]
        have hF : cutEdgesOfTree G A T_B e = true :=
          (cutEdgesOfTree_iff G A T_B e).mpr ⟨hcr, i, heq, hTi⟩
        exact hJ_VA e hF (G.u e) hAu (by simp [isIncident])
  v_mem := fun e he => by
    cases Bool.or_eq_true_iff.mp he with
    | inl hJe =>
      have hAv := (hJ_in_A e hJe).2
      simp only [hAv, ↓reduceIte]
      exact J.v_mem e hJe
    | inr hBe =>
      have ⟨i, _, hi⟩ := List.any_eq_true.mp hBe
      have ⟨heq_b, hTi⟩ := Bool.and_eq_true_iff.mp hi
      have heq : contractEdgeMap G A i = e := beq_iff_eq.mp heq_b
      cases hAv : A (G.v e)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hv := T_B.v_mem i hTi
        change T_B.verts (contractProj A (G.v (contractEdgeMap G A i))) = true at hv
        rwa [heq] at hv
      · simp only [↓reduceIte]
        have hnotboth := contractEdgeMap_mem G A i
        rw [heq, hAv] at hnotboth
        have hAu : A (G.u e) = false := by cases h : A (G.u e) <;> simp_all
        have hcr : G.crosses A e = true := by simp [Multigraph.crosses, hAu, hAv]
        have hF : cutEdgesOfTree G A T_B e = true :=
          (cutEdgesOfTree_iff G A T_B e).mpr ⟨hcr, i, heq, hTi⟩
        exact hJ_VA e hF (G.v e) hAv (by simp [isIncident])

private theorem ag_lt_outside_of_ne_contractVertex {n : Nat} {A : Fin n → Bool}
    {z' : Fin ((outsideVerts A).length + 1)} (hz : z' ≠ contractVertex A) :
    z'.val < (outsideVerts A).length := by
  have hlt := z'.isLt
  by_cases h : z'.val < (outsideVerts A).length
  · exact h
  · exfalso; apply hz; apply Fin.ext; simp only [contractVertex]; omega

private def ag_unproj {n : Nat} (A : Fin n → Bool)
    (z' : Fin ((outsideVerts A).length + 1)) (hz : z' ≠ contractVertex A) : Fin n :=
  (outsideVerts A)[z'.val]'(ag_lt_outside_of_ne_contractVertex hz)

private theorem ag_unproj_not_A {n : Nat} (A : Fin n → Bool)
    (z' : Fin ((outsideVerts A).length + 1)) (hz : z' ≠ contractVertex A) :
    A (ag_unproj A z' hz) = false :=
  (mem_outsideVerts_iff A _).mp
    (getElem_mem_list (outsideVerts A) z'.val (ag_lt_outside_of_ne_contractVertex hz))

private theorem ag_contractProj_unproj {n : Nat} (A : Fin n → Bool)
    (z' : Fin ((outsideVerts A).length + 1)) (hz : z' ≠ contractVertex A) :
    contractProj A (ag_unproj A z' hz) = z' := by
  unfold ag_unproj
  have hlt := ag_lt_outside_of_ne_contractVertex hz
  have h := contractProj_outside_getElem A ⟨z'.val, hlt⟩
  exact h.trans (Fin.ext rfl)

private theorem ag_unproj_contractProj {n : Nat} (A : Fin n → Bool) {x : Fin n} (hAx : A x = false) :
    ag_unproj A (contractProj A x) (contractProj_ne_of_not_mem A hAx) = x :=
  contractProj_inj_outside A (ag_unproj_not_A A _ _) hAx (ag_contractProj_unproj A _ _)

private def ag_liftOutsideWalk {n m : Nat} {G : Multigraph n m} {A : Fin n → Bool}
    {T_B : Subgraph (contractShore G A)} {J : Subgraph G}
    (hJ_in_A : ∀ e : Fin m, J.edges e = true → A (G.u e) = true ∧ A (G.v e) = true)
    (hJ_VA : ∀ e : Fin m, cutEdgesOfTree G A T_B e = true →
      ∀ v : Fin n, A v = true → isIncident G v e = true → J.verts v = true)
    {a' b' : Fin ((outsideVerts A).length + 1)} :
    (w : Walk T_B a' b') →
    (ha : a' ≠ contractVertex A) →
    (hb : b' ≠ contractVertex A) →
    (havoid : ∀ z', z' ∈ w.vertList → z' ≠ contractVertex A) →
    Walk (ag_spliceSubgraph G A T_B J hJ_in_A hJ_VA) (ag_unproj A a' ha) (ag_unproj A b' hb)
  | .nil hx, ha, hb, _ => by
    refine Walk.nil ?_
    unfold ag_spliceSubgraph
    dsimp only
    rw [ag_unproj_not_A A a' ha]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ag_contractProj_unproj A a' ha]
    exact hx
  | @Walk.cons _ _ _ _ a' y' _ i hi hlink rest, ha, hb, havoid => by
    have hy : y' ≠ contractVertex A := havoid y' (List.Mem.tail _ rest.start_mem_vertList)
    have havoid' : ∀ z', z' ∈ rest.vertList → z' ≠ contractVertex A :=
      fun z' hz' => havoid z' (List.Mem.tail _ hz')
    let e := contractEdgeMap G A i
    have he_H : (ag_spliceSubgraph G A T_B J hJ_in_A hJ_VA).edges e = true := by
      unfold ag_spliceSubgraph
      apply Bool.or_eq_true_iff.mpr; right
      exact List.any_eq_true.mpr ⟨i, mem_finRange i, by simp [e, hi]⟩
    have hlink_G : G.isLink e (ag_unproj A a' ha) (ag_unproj A y' hy) := by
      have hl' : (contractProj A (G.u e) = a' ∧ contractProj A (G.v e) = y') ∨
                 (contractProj A (G.u e) = y' ∧ contractProj A (G.v e) = a') := hlink
      cases hl' with
      | inl h =>
        have hAu : A (G.u e) = false := by
          cases hu : A (G.u e)
          · rfl
          · exact absurd ((contractProj_of_mem A hu).symm.trans h.1).symm ha
        have hAv : A (G.v e) = false := by
          cases hv : A (G.v e)
          · rfl
          · exact absurd ((contractProj_of_mem A hv).symm.trans h.2).symm hy
        have h1 : G.u e = ag_unproj A a' ha :=
          contractProj_inj_outside A hAu (ag_unproj_not_A A a' ha) (h.1.trans (ag_contractProj_unproj A a' ha).symm)
        have h2 : G.v e = ag_unproj A y' hy :=
          contractProj_inj_outside A hAv (ag_unproj_not_A A y' hy) (h.2.trans (ag_contractProj_unproj A y' hy).symm)
        exact Or.inl ⟨h1, h2⟩
      | inr h =>
        have hAu : A (G.u e) = false := by
          cases hu : A (G.u e)
          · rfl
          · exact absurd ((contractProj_of_mem A hu).symm.trans h.1).symm hy
        have hAv : A (G.v e) = false := by
          cases hv : A (G.v e)
          · rfl
          · exact absurd ((contractProj_of_mem A hv).symm.trans h.2).symm ha
        have h1 : G.u e = ag_unproj A y' hy :=
          contractProj_inj_outside A hAu (ag_unproj_not_A A y' hy) (h.1.trans (ag_contractProj_unproj A y' hy).symm)
        have h2 : G.v e = ag_unproj A a' ha :=
          contractProj_inj_outside A hAv (ag_unproj_not_A A a' ha) (h.2.trans (ag_contractProj_unproj A a' ha).symm)
        exact Or.inr ⟨h1, h2⟩
    exact Walk.cons e he_H hlink_G (ag_liftOutsideWalk hJ_in_A hJ_VA rest hy hb havoid')

private theorem ag_spliceSubgraph_connected {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (T_B : Subgraph (contractShore G A)) (J : Subgraph G)
    (hJ_verts_A : ∀ v : Fin n, J.verts v = true → A v = true)
    (hJ_in_A : ∀ e : Fin m, J.edges e = true → A (G.u e) = true ∧ A (G.v e) = true)
    (hJ_VA : ∀ e : Fin m, cutEdgesOfTree G A T_B e = true →
      ∀ v : Fin n, A v = true → isIncident G v e = true → J.verts v = true)
    (hJ_conn : J.IsConnected)
    (hTB_conn : T_B.IsConnected)
    (hsA_mem : T_B.verts (contractVertex A) = true) :
    (ag_spliceSubgraph G A T_B J hJ_in_A hJ_VA).IsConnected := by
  let H := ag_spliceSubgraph G A T_B J hJ_in_A hJ_VA
  have hJ_le_V : ∀ v, J.verts v = true → H.verts v = true := fun v hv => by
    unfold H ag_spliceSubgraph; simp [hJ_verts_A v hv, hv]
  have hJ_le_E : ∀ e, J.edges e = true → H.edges e = true := fun e he => by
    unfold H ag_spliceSubgraph; simp [he]
  have ⟨v0, hv0⟩ := hJ_conn.1
  have hto_v0 : ∀ x : Fin n, H.verts x = true → Nonempty (Walk H x v0) := by
    intro x hx
    cases hAx : A x
    · have hx_TB : T_B.verts (contractProj A x) = true := by
        unfold H ag_spliceSubgraph at hx; simpa [hAx] using hx
      have ⟨w⟩ := hTB_conn.2 (contractProj A x) (contractVertex A) hx_TB hsA_mem
      have hx_ne_b : (contractProj A x == contractVertex A) = false := by
        cases h : (contractProj A x == contractVertex A)
        · rfl
        · exact absurd (beq_iff_eq.mp h) (contractProj_ne_of_not_mem A hAx)
      have ⟨u', v', i, hi, hlink, pref, hu'_b, hv'_b, _, hpref, _, _⟩ :=
        w.firstHit (fun z' => z' == contractVertex A) hx_ne_b (beq_self_eq_true _)
      have hv'_eq : v' = contractVertex A := beq_iff_eq.mp hv'_b
      subst hv'_eq
      have hu'_ne : u' ≠ contractVertex A := fun heq => by
        rw [heq, beq_self_eq_true] at hu'_b; cases hu'_b
      have hx'_ne : contractProj A x ≠ contractVertex A := contractProj_ne_of_not_mem A hAx
      have havoid : ∀ z', z' ∈ pref.vertList → z' ≠ contractVertex A := by
        intro z' hz' heq
        have hf := hpref z' hz'
        rw [heq, beq_self_eq_true] at hf; cases hf
      have wpref : Walk H x (ag_unproj A u' hu'_ne) := by
        rw [← ag_unproj_contractProj A hAx]
        exact ag_liftOutsideWalk hJ_in_A hJ_VA pref hx'_ne hu'_ne havoid
      let e := contractEdgeMap G A i
      have he_H : H.edges e = true := by
        unfold H ag_spliceSubgraph
        apply Bool.or_eq_true_iff.mpr; right
        exact List.any_eq_true.mpr ⟨i, mem_finRange i, by simp [e, hi]⟩
      have hinc_sA : isIncident (contractShore G A) (contractVertex A) i = true :=
        ag_isIncident_of_isLink (isLink_symm hlink)
      have hcr : G.crosses A e = true := (contractShore_incident_vertex_iff G A i).mp hinc_sA
      have hFe : cutEdgesOfTree G A T_B e = true :=
        (cutEdgesOfTree_iff G A T_B e).mpr ⟨hcr, i, rfl, hi⟩
      have ⟨a_e, hAa, hlink_e⟩ : ∃ a_e : Fin n, A a_e = true ∧ G.isLink e (ag_unproj A u' hu'_ne) a_e := by
        have hl' : (contractProj A (G.u e) = u' ∧ contractProj A (G.v e) = contractVertex A) ∨
                   (contractProj A (G.u e) = contractVertex A ∧ contractProj A (G.v e) = u') := hlink
        cases hl' with
        | inl h =>
          have hAu : A (G.u e) = false := by
            cases hu : A (G.u e)
            · rfl
            · exact absurd ((contractProj_of_mem A hu).symm.trans h.1).symm hu'_ne
          have hAv : A (G.v e) = true := (contractProj_eq_vertex_iff A (G.v e)).mp h.2
          have hu_eq : G.u e = ag_unproj A u' hu'_ne :=
            contractProj_inj_outside A hAu (ag_unproj_not_A A u' hu'_ne)
              (h.1.trans (ag_contractProj_unproj A u' hu'_ne).symm)
          exact ⟨G.v e, hAv, Or.inl ⟨hu_eq, rfl⟩⟩
        | inr h =>
          have hAv : A (G.v e) = false := by
            cases hv : A (G.v e)
            · rfl
            · exact absurd ((contractProj_of_mem A hv).symm.trans h.2).symm hu'_ne
          have hAu : A (G.u e) = true := (contractProj_eq_vertex_iff A (G.u e)).mp h.1
          have hv_eq : G.v e = ag_unproj A u' hu'_ne :=
            contractProj_inj_outside A hAv (ag_unproj_not_A A u' hu'_ne)
              (h.2.trans (ag_contractProj_unproj A u' hu'_ne).symm)
          exact ⟨G.u e, hAu, Or.inr ⟨rfl, hv_eq⟩⟩
      have ha_J : J.verts a_e = true := hJ_VA e hFe a_e hAa (ag_isIncident_of_isLink (isLink_symm hlink_e))
      have ⟨wJ⟩ := hJ_conn.2 a_e v0 ha_J hv0
      exact ⟨wpref.append (Walk.cons e he_H hlink_e (wJ.of_le hJ_le_V hJ_le_E))⟩
    · have hx_J : J.verts x = true := by
        unfold H ag_spliceSubgraph at hx; simpa [hAx] using hx
      have ⟨wJ⟩ := hJ_conn.2 x v0 hx_J hv0
      exact ⟨wJ.of_le hJ_le_V hJ_le_E⟩
  refine ⟨⟨v0, hJ_le_V v0 hv0⟩, ?_⟩
  intro x y hx hy
  have ⟨wx⟩ := hto_v0 x hx
  have ⟨wy⟩ := hto_v0 y hy
  exact ⟨wx.append wy.reverse⟩

private theorem ag_spliceSubgraph_edgeDisjoint {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    {TB0 TB1 : Subgraph (contractShore G A)} {J1 J2 : Subgraph G}
    (hJ1_in_A : ∀ e : Fin m, J1.edges e = true → A (G.u e) = true ∧ A (G.v e) = true)
    (hJ2_in_A : ∀ e : Fin m, J2.edges e = true → A (G.u e) = true ∧ A (G.v e) = true)
    (hJ1_VA : ∀ e : Fin m, cutEdgesOfTree G A TB0 e = true →
      ∀ v : Fin n, A v = true → isIncident G v e = true → J1.verts v = true)
    (hJ2_VA : ∀ e : Fin m, cutEdgesOfTree G A TB1 e = true →
      ∀ v : Fin n, A v = true → isIncident G v e = true → J2.verts v = true)
    (hJ_disj : ∀ e : Fin m, J1.edges e = true → J2.edges e = false)
    (hTB_disj : ∀ i : Fin (contractEdges G A).length, TB0.edges i = true → TB1.edges i = false) :
    ∀ e : Fin m,
      (ag_spliceSubgraph G A TB0 J1 hJ1_in_A hJ1_VA).edges e = true →
      (ag_spliceSubgraph G A TB1 J2 hJ2_in_A hJ2_VA).edges e = false := by
  intro e he1
  cases he2 : (ag_spliceSubgraph G A TB1 J2 hJ2_in_A hJ2_VA).edges e
  · rfl
  · exfalso
    unfold ag_spliceSubgraph at he1 he2
    cases Bool.or_eq_true_iff.mp he1 with
    | inl hJ1e =>
      cases Bool.or_eq_true_iff.mp he2 with
      | inl hJ2e =>
        have := hJ_disj e hJ1e
        rw [this] at hJ2e; cases hJ2e
      | inr hB2e =>
        have ⟨i2, _, hi2⟩ := List.any_eq_true.mp hB2e
        have heq : contractEdgeMap G A i2 = e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hi2).1
        have hnot := contractEdgeMap_mem G A i2
        have ⟨hAu, hAv⟩ := hJ1_in_A e hJ1e
        rw [heq, hAu, hAv] at hnot; cases hnot
    | inr hB1e =>
      have ⟨i1, _, hi1⟩ := List.any_eq_true.mp hB1e
      have ⟨heq1_b, hTi1⟩ := Bool.and_eq_true_iff.mp hi1
      have heq1 : contractEdgeMap G A i1 = e := beq_iff_eq.mp heq1_b
      cases Bool.or_eq_true_iff.mp he2 with
      | inl hJ2e =>
        have hnot := contractEdgeMap_mem G A i1
        have ⟨hAu, hAv⟩ := hJ2_in_A e hJ2e
        rw [heq1, hAu, hAv] at hnot; cases hnot
      | inr hB2e =>
        have ⟨i2, _, hi2⟩ := List.any_eq_true.mp hB2e
        have ⟨heq2_b, hTi2⟩ := Bool.and_eq_true_iff.mp hi2
        have heq2 : contractEdgeMap G A i2 = e := beq_iff_eq.mp heq2_b
        have hieq : i1 = i2 := contractEdgeMap_inj G A (heq1.trans heq2.symm)
        subst i2
        have := hTB_disj i1 hTi1
        rw [this] at hTi2; cases hTi2

/-- **Unified Single-Shore Child-Atom Gluing (`n' ≥ 2`)**:
Given a `ChildAtomPlan` for a card-minimal nontrivial tight `L`-cut shore `A` and a tight-unused
`k`-Steiner tree packing `TB` of `G / A`, realizes `J_1, ..., J_k ⊆ G[A]`, splices them with `TB`,
and extracts `HasTightUnusedSteinerPacking G S k L`. -/
theorem gluing_of_childAtomPlan {k L n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hA : IsNontrivialTightCut G S L A)
    (hmin : ∀ X, IsNontrivialTightCut G S L X → setCard A ≤ setCard X)
    (TB : Fin k → Subgraph (contractShore G A))
    (hTB_tree : ∀ i : Fin k, IsSteinerTree (contractShore G A) (contractTerminals A S) (TB i))
    (hTB_disj : ∀ i j, i ≠ j → ∀ idx, (TB i).edges idx = true → (TB j).edges idx = false)
    (hTB_unused : TightUnusedAt (contractShore G A) (contractTerminals A S) L TB)
    (plan : ChildAtomPlan k L (vertsOf (setInter A S)).length (activeAtomEdges G S A).length
              (extractChildAtom G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused)) :
    HasTightUnusedSteinerPacking G S k L := by
  let S1 := setInter A S
  let act := activeAtomEdges G S A
  let M := act.length
  let n' := (vertsOf S1).length
  let toV : Fin n' → Fin n := fun v => (vertsOf S1)[v.val]'v.isLt
  let inst := extractChildAtom G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused
  have htoV_S1 : ∀ v : Fin n', S1 (toV v) = true := fun v =>
    (mem_vertsOf_iff S1 _).mp (getElem_mem_list (vertsOf S1) v.val v.isLt)
  have htoV_A : ∀ v : Fin n', A (toV v) = true := fun v => (Bool.and_eq_true_iff.mp (htoV_S1 v)).1
  have htoV_S : ∀ v : Fin n', S (toV v) = true := fun v => (Bool.and_eq_true_iff.mp (htoV_S1 v)).2
  have htoV_inj : ∀ {a b : Fin n'}, toV a = toV b → a = b := fun h =>
    getElem_inj_of_noDup (noDup_vertsOf S1) h
  have hnd_act : NoDup act := ag_noDup_activeAtomEdges G S A
  -- Define internal realized subgraphs `J i ⊆ G[A]`.
  let J : Fin k → Subgraph G := fun i => {
    verts := fun x =>
      S1 x ||
      (List.finRange M).any (fun h =>
        match act[h.val]'h.isLt with
        | .inr w =>
            (w == x) &&
            match plan.assign h with
            | some (c, _, _) => c == i
            | none => inst.kind h == .qEdge i
        | .inl _ => false)
    edges := fun e =>
      (List.finRange M).any (fun h =>
        match act[h.val]'h.isLt with
        | .inl e' =>
            (e' == e) &&
            match plan.assign h with
            | some (c, _, _) => c == i
            | none => false
        | .inr w =>
            match plan.assign h with
            | some (c, a, b) =>
                (c == i) && (isLinkBool G e w (toV a) || isLinkBool G e w (toV b))
            | none =>
                (inst.kind h == .qEdge i) &&
                match plan.attach h with
                | some x => isLinkBool G e w (toV x)
                | none => false)
    u_mem := fun e he => by
      have ⟨h, _, hh⟩ := List.any_eq_true.mp he
      cases hact : act[h.val]'h.isLt with
      | inl e' =>
        rw [hact] at hh
        have heq : e' = e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh).1
        subst e'
        have ⟨hu, _⟩ := ag_activeAtomEdges_inl_mem G S A h e hact
        simp [S1, hu]
      | inr w =>
        rw [hact] at hh
        cases hass : plan.assign h with
        | some p =>
          rcases p with ⟨c, a, b⟩
          rw [hass] at hh
          have ⟨hci, hlnk⟩ := Bool.and_eq_true_iff.mp hh
          have hmem_w : (List.finRange M).any (fun h' =>
              match act[h'.val]'h'.isLt with
              | .inr w' => (w' == w) && match plan.assign h' with | some (c', _, _) => c' == i | none => inst.kind h' == .qEdge i
              | .inl _ => false) = true :=
            List.any_eq_true.mpr ⟨h, mem_finRange h, by rw [hact, hass]; simp [hci]⟩
          have hl : G.isLink e w (toV a) ∨ G.isLink e w (toV b) := by
            cases Bool.or_eq_true_iff.mp hlnk with
            | inl ha => exact Or.inl ((isLinkBool_iff _ _ _ _).mp ha)
            | inr hb => exact Or.inr ((isLinkBool_iff _ _ _ _).mp hb)
          rcases hl with hl | hl <;> cases hl with
          | inl h1 => rw [h1.1]; simp [hmem_w]
          | inr h1 => rw [h1.1]; simp [htoV_S1]
        | none =>
          rw [hass] at hh
          have ⟨hq, hatt⟩ := Bool.and_eq_true_iff.mp hh
          cases ha : plan.attach h with
          | none => rw [ha] at hatt; cases hatt
          | some x =>
            rw [ha] at hatt
            have hl := (isLinkBool_iff G e w (toV x)).mp hatt
            have hmem_w : (List.finRange M).any (fun h' =>
                match act[h'.val]'h'.isLt with
                | .inr w' => (w' == w) && match plan.assign h' with | some (c', _, _) => c' == i | none => inst.kind h' == .qEdge i
                | .inl _ => false) = true :=
              List.any_eq_true.mpr ⟨h, mem_finRange h, by rw [hact, hass]; simp [hq]⟩
            cases hl with
            | inl h1 => rw [h1.1]; simp [hmem_w]
            | inr h1 => rw [h1.1]; simp [htoV_S1]
    v_mem := fun e he => by
      have ⟨h, _, hh⟩ := List.any_eq_true.mp he
      cases hact : act[h.val]'h.isLt with
      | inl e' =>
        rw [hact] at hh
        have heq : e' = e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh).1
        subst e'
        have ⟨_, hv⟩ := ag_activeAtomEdges_inl_mem G S A h e hact
        simp [S1, hv]
      | inr w =>
        rw [hact] at hh
        cases hass : plan.assign h with
        | some p =>
          rcases p with ⟨c, a, b⟩
          rw [hass] at hh
          have ⟨hci, hlnk⟩ := Bool.and_eq_true_iff.mp hh
          have hmem_w : (List.finRange M).any (fun h' =>
              match act[h'.val]'h'.isLt with
              | .inr w' => (w' == w) && match plan.assign h' with | some (c', _, _) => c' == i | none => inst.kind h' == .qEdge i
              | .inl _ => false) = true :=
            List.any_eq_true.mpr ⟨h, mem_finRange h, by rw [hact, hass]; simp [hci]⟩
          have hl : G.isLink e w (toV a) ∨ G.isLink e w (toV b) := by
            cases Bool.or_eq_true_iff.mp hlnk with
            | inl ha => exact Or.inl ((isLinkBool_iff _ _ _ _).mp ha)
            | inr hb => exact Or.inr ((isLinkBool_iff _ _ _ _).mp hb)
          rcases hl with hl | hl <;> cases hl with
          | inl h1 => rw [h1.2]; simp [htoV_S1]
          | inr h1 => rw [h1.2]; simp [hmem_w]
        | none =>
          rw [hass] at hh
          have ⟨hq, hatt⟩ := Bool.and_eq_true_iff.mp hh
          cases ha : plan.attach h with
          | none => rw [ha] at hatt; cases hatt
          | some x =>
            rw [ha] at hatt
            have hl := (isLinkBool_iff G e w (toV x)).mp hatt
            have hmem_w : (List.finRange M).any (fun h' =>
                match act[h'.val]'h'.isLt with
                | .inr w' => (w' == w) && match plan.assign h' with | some (c', _, _) => c' == i | none => inst.kind h' == .qEdge i
                | .inl _ => false) = true :=
              List.any_eq_true.mpr ⟨h, mem_finRange h, by rw [hact, hass]; simp [hq]⟩
            cases hl with
            | inl h1 => rw [h1.2]; simp [htoV_S1]
            | inr h1 => rw [h1.2]; simp [hmem_w]
  }
  have hJ_verts_A : ∀ (i : Fin k) (v : Fin n), (J i).verts v = true → A v = true := by
    intro i v hv
    cases Bool.or_eq_true_iff.mp hv with
    | inl hS1 => exact (Bool.and_eq_true_iff.mp hS1).1
    | inr hw_any =>
      have ⟨h, _, hh⟩ := List.any_eq_true.mp hw_any
      cases hact : act[h.val]'h.isLt with
      | inl _ => rw [hact] at hh; cases hh
      | inr w =>
        rw [hact] at hh
        have hweq : w = v := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh).1
        subst w
        exact (ag_activeAtomEdges_inr_mem G S A h v hact).1
  have hJ_in_A : ∀ (i : Fin k) (e : Fin m), (J i).edges e = true → A (G.u e) = true ∧ A (G.v e) = true :=
    fun i e he => ⟨hJ_verts_A i (G.u e) ((J i).u_mem e he), hJ_verts_A i (G.v e) ((J i).v_mem e he)⟩
  have hJ_VA : ∀ (i : Fin k) (e : Fin m), cutEdgesOfTree G A (TB i) e = true →
      ∀ v : Fin n, A v = true → isIncident G v e = true → (J i).verts v = true := by
    intro i e hFe v hAv hinc
    cases hSv : S v
    · have hm : Sum.inr v ∈ act := ag_mem_activeAtomEdges_inr G S A v hAv hSv
      let h := findFin act (.inr v) hm
      have hact : act[h.val]'h.isLt = .inr v := getElem_findFin act (.inr v) hm
      have hq : inst.kind h = .qEdge i :=
        (extractChildAtom_kind_inr_qEdge G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused h v hact i).mpr
          ⟨e, hFe, hinc⟩
      apply Bool.or_eq_true_iff.mpr; right
      refine List.any_eq_true.mpr ⟨h, mem_finRange h, ?_⟩
      rw [hact]
      cases hass : plan.assign h with
      | none => simp [hq]
      | some p =>
        rcases p with ⟨c, a, b⟩
        have hci : c = i := (plan.valid_assign h c a b hass).2.2.2 i hq
        simp [hci]
    · apply Bool.or_eq_true_iff.mpr; left
      simp [S1, setInter, hAv, hSv]
  have hJ_conn : ∀ i : Fin k, (J i).IsConnected := by
    intro i
    have hS1_v : ∀ v : Fin n', (J i).verts (toV v) = true := fun v => by simp [J, htoV_S1 v]
    have hstep_walk : ∀ {a b : Fin n'} {h : Fin M},
        plan.assign h = some (i, a, b) → Nonempty (Walk (J i) (toV a) (toV b)) := by
      intro a b h hass
      have ⟨hab, hinca, hincb, _⟩ := plan.valid_assign h i a b hass
      cases hact : act[h.val]'h.isLt with
      | inl e =>
        have hia := (extractChildAtom_inc_inl G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused h e hact a).mp hinca
        have hib := (extractChildAtom_inc_inl G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused h e hact b).mp hincb
        have hlink : G.isLink e (toV a) (toV b) :=
          ag_isLink_of_two_incidents (fun heq => hab (htoV_inj heq)) hia hib
        have he_J : (J i).edges e = true :=
          List.any_eq_true.mpr ⟨h, mem_finRange h, by rw [hact, hass]; simp⟩
        exact ⟨Walk.cons e he_J hlink (.nil (hS1_v b))⟩
      | inr w =>
        have ⟨e1, hl1⟩ := (extractChildAtom_inc_inr G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused h w hact a).mp hinca
        have ⟨e2, hl2⟩ := (extractChildAtom_inc_inr G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused h w hact b).mp hincb
        have he1_J : (J i).edges e1 = true :=
          List.any_eq_true.mpr ⟨h, mem_finRange h, by
            rw [hact, hass]; simp [(isLinkBool_iff G e1 w (toV a)).mpr hl1]⟩
        have he2_J : (J i).edges e2 = true :=
          List.any_eq_true.mpr ⟨h, mem_finRange h, by
            rw [hact, hass]; simp [(isLinkBool_iff G e2 w (toV b)).mpr hl2]⟩
        exact ⟨Walk.cons e1 he1_J (isLink_symm hl1)
          (Walk.cons e2 he2_J hl2 (.nil (hS1_v b)))⟩
    have hreach : ∀ {a b : Fin n'},
        AdjReach (fun x y => ∃ h : Fin M, plan.assign h = some (i, x, y) ∨ plan.assign h = some (i, y, x)) a b →
        Nonempty (Walk (J i) (toV a) (toV b)) := by
      intro a b hr
      induction hr with
      | refl x => exact ⟨Walk.nil (hS1_v x)⟩
      | step hxy _ ih =>
        have ⟨wrest⟩ := ih
        rcases hxy with ⟨h, hl | hr⟩
        · have ⟨ws⟩ := hstep_walk hl; exact ⟨ws.append wrest⟩
        · have ⟨ws⟩ := hstep_walk hr; exact ⟨ws.reverse.append wrest⟩
    have hto_S1 : ∀ x : Fin n, (J i).verts x = true → ∃ a : Fin n', Nonempty (Walk (J i) x (toV a)) := by
      intro x hx
      cases Bool.or_eq_true_iff.mp hx with
      | inl hS1x =>
        have hm := (mem_vertsOf_iff S1 x).mpr hS1x
        let a := findFin (vertsOf S1) x hm
        have hax : toV a = x := getElem_findFin (vertsOf S1) x hm
        exact ⟨a, ⟨by rw [hax]; exact Walk.nil hx⟩⟩
      | inr hw_any =>
        have ⟨h, _, hh⟩ := List.any_eq_true.mp hw_any
        cases hact : act[h.val]'h.isLt with
        | inl _ => rw [hact] at hh; cases hh
        | inr w =>
          rw [hact] at hh
          have ⟨hwx, hcond⟩ := Bool.and_eq_true_iff.mp hh
          have h1 : w = x := beq_iff_eq.mp hwx
          subst w
          cases hass : plan.assign h with
          | some p =>
            rcases p with ⟨c, a, b⟩
            rw [hass] at hcond
            have hci : c = i := beq_iff_eq.mp hcond
            subst c
            have ⟨_, hinca, _, _⟩ := plan.valid_assign h i a b hass
            have ⟨e1, hl1⟩ := (extractChildAtom_inc_inr G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused h x hact a).mp hinca
            have he1_J : (J i).edges e1 = true :=
              List.any_eq_true.mpr ⟨h, mem_finRange h, by
                rw [hact, hass]; simp [(isLinkBool_iff G e1 x (toV a)).mpr hl1]⟩
            exact ⟨a, ⟨Walk.cons e1 he1_J hl1 (.nil (hS1_v a))⟩⟩
          | none =>
            rw [hass] at hcond
            have hqi : inst.kind h = .qEdge i := (atomEdgeKind_beq_iff _ _).mp hcond
            have ⟨a, hatt, hinca⟩ := plan.valid_attach h i hqi hass
            have ⟨e1, hl1⟩ := (extractChildAtom_inc_inr G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused h x hact a).mp hinca
            have he1_J : (J i).edges e1 = true :=
              List.any_eq_true.mpr ⟨h, mem_finRange h, by
                rw [hact, hass, hqi, hatt]; simp [(isLinkBool_iff G e1 x (toV a)).mpr hl1]⟩
            exact ⟨a, ⟨Walk.cons e1 he1_J hl1 (.nil (hS1_v a))⟩⟩
    have ⟨hn'_pos, hconn_i⟩ := plan.connected i
    refine ⟨⟨toV ⟨0, hn'_pos⟩, hS1_v ⟨0, hn'_pos⟩⟩, ?_⟩
    intro x y hx hy
    have ⟨ax, ⟨wx⟩⟩ := hto_S1 x hx
    have ⟨ay, ⟨wy⟩⟩ := hto_S1 y hy
    have ⟨wxy⟩ := hreach (hconn_i ax ay)
    exact ⟨wx.append (wxy.append wy.reverse)⟩
  have hJ_disj : ∀ i j : Fin k, i ≠ j → ∀ e : Fin m, (J i).edges e = true → (J j).edges e = false := by
    intro i j hij e hei
    cases hej : (J j).edges e
    · rfl
    · exfalso
      have ⟨h1, _, hh1⟩ := List.any_eq_true.mp hei
      have ⟨h2, _, hh2⟩ := List.any_eq_true.mp hej
      -- Extract the color and endpoint structure from `h1` and `h2`.
      have hspec : ∀ (c : Fin k) (h : Fin M),
          (match act[h.val]'h.isLt with
            | .inl e' => (e' == e) && match plan.assign h with | some (c', _, _) => c' == c | none => false
            | .inr w => match plan.assign h with
                | some (c', a, b) => (c' == c) && (isLinkBool G e w (toV a) || isLinkBool G e w (toV b))
                | none => (inst.kind h == .qEdge c) && match plan.attach h with | some x => isLinkBool G e w (toV x) | none => false) = true →
          (act[h.val]'h.isLt = .inl e ∧ S (G.u e) = true ∧ S (G.v e) = true ∧
            ∃ a b, plan.assign h = some (c, a, b)) ∨
          (∃ w x, act[h.val]'h.isLt = .inr w ∧ S w = false ∧ S x = true ∧ G.isLink e w x ∧
            ((∃ a b, plan.assign h = some (c, a, b)) ∨ (plan.assign h = none ∧ inst.kind h = .qEdge c))) := by
        intro c h hh
        cases hact : act[h.val]'h.isLt with
        | inl e' =>
          rw [hact] at hh
          have hpair := Bool.and_eq_true_iff.mp hh
          have heq_b := hpair.1
          have hrest := hpair.2
          have heq : e' = e := beq_iff_eq.mp heq_b
          subst e'
          have hmem_e := ag_activeAtomEdges_inl_mem G S A h e hact
          have hu := hmem_e.1
          have hv := hmem_e.2
          cases hass : plan.assign h with
          | none => rw [hass] at hrest; cases hrest
          | some p =>
            rcases p with ⟨c', a, b⟩
            rw [hass] at hrest
            have hc' : c' = c := beq_iff_eq.mp hrest
            subst c'
            exact Or.inl ⟨rfl, (Bool.and_eq_true_iff.mp hu).2, (Bool.and_eq_true_iff.mp hv).2, a, b, rfl⟩
        | inr w =>
          rw [hact] at hh
          have hSw := (ag_activeAtomEdges_inr_mem G S A h w hact).2
          cases hass : plan.assign h with
          | some p =>
            rcases p with ⟨c', a, b⟩
            rw [hass] at hh
            have hpair := Bool.and_eq_true_iff.mp hh
            have hc' := hpair.1
            have hlnk := hpair.2
            have hce : c' = c := beq_iff_eq.mp hc'
            subst c'
            cases Bool.or_eq_true_iff.mp hlnk with
            | inl ha => exact Or.inr ⟨w, toV a, rfl, hSw, htoV_S a, (isLinkBool_iff _ _ _ _).mp ha, Or.inl ⟨a, b, rfl⟩⟩
            | inr hb => exact Or.inr ⟨w, toV b, rfl, hSw, htoV_S b, (isLinkBool_iff _ _ _ _).mp hb, Or.inl ⟨a, b, rfl⟩⟩
          | none =>
            rw [hass] at hh
            have hpair := Bool.and_eq_true_iff.mp hh
            have hq := hpair.1
            have hatt := hpair.2
            have hqc : inst.kind h = .qEdge c := (atomEdgeKind_beq_iff _ _).mp hq
            cases ha : plan.attach h with
            | none => rw [ha] at hatt; cases hatt
            | some x =>
              rw [ha] at hatt
              exact Or.inr ⟨w, toV x, rfl, hSw, htoV_S x, (isLinkBool_iff _ _ _ _).mp hatt, Or.inr ⟨rfl, hqc⟩⟩
      rcases hspec i h1 hh1 with ⟨ha1, hSu, hSv, a1, b1, hass1⟩ | ⟨w1, x1, ha1, hSw1, hSx1, hl1, hc1⟩
      · rcases hspec j h2 hh2 with ⟨ha2, _, _, a2, b2, hass2⟩ | ⟨w2, x2, ha2, hSw2, _, hl2, _⟩
        · have hh_eq : h1 = h2 := getElem_inj_of_noDup hnd_act (ha1.trans ha2.symm)
          subst hh_eq
          rw [hass1] at hass2
          exact hij (Prod.mk.inj (Option.some.inj hass2)).1
        · cases hl2 with
          | inl h => rw [h.1, hSw2] at hSu; cases hSu
          | inr h => rw [h.2, hSw2] at hSv; cases hSv
      · rcases hspec j h2 hh2 with ⟨ha2, hSu, hSv, _, _, _⟩ | ⟨w2, x2, ha2, hSw2, hSx2, hl2, hc2⟩
        · cases hl1 with
          | inl h => rw [h.1, hSw1] at hSu; cases hSu
          | inr h => rw [h.2, hSw1] at hSv; cases hSv
        · have hw_eq : w1 = w2 := by
            cases isLink_eq_pairs hl1 hl2 with
            | inl h => exact h.1
            | inr h => rw [h.1, hSx2] at hSw1; cases hSw1
          subst hw_eq
          have hh_eq : h1 = h2 := getElem_inj_of_noDup hnd_act (ha1.trans ha2.symm)
          subst hh_eq
          rcases hc1 with ⟨_, _, hass1⟩ | ⟨hnone1, hq1⟩
          · rcases hc2 with ⟨_, _, hass2⟩ | ⟨hnone2, _⟩
            · rw [hass1] at hass2; exact hij (Prod.mk.inj (Option.some.inj hass2)).1
            · rw [hass1] at hnone2; cases hnone2
          · rcases hc2 with ⟨_, _, hass2⟩ | ⟨_, hq2⟩
            · rw [hnone1] at hass2; cases hass2
            · rw [hq1] at hq2; exact hij (AtomEdgeKind.qEdge.inj hq2)
  -- Splice `TB i` and `J i` across `A`.
  let H : Fin k → Subgraph G := fun i =>
    ag_spliceSubgraph G A (TB i) (J i) (hJ_in_A i) (hJ_VA i)
  have hsA_term : contractTerminals A S (contractVertex A) = true := by
    have ⟨a, ha⟩ := (setCard_pos_iff (setInter A S)).mp (by have := hA.1; omega)
    have ⟨hAa, hSa⟩ := Bool.and_eq_true_iff.mp ha
    exact (contractTerminals_iff A S (contractVertex A)).mpr ⟨a, contractProj_of_mem A hAa, hSa⟩
  apply tightPacking_of_edgeDisjoint_connected H
  · intro i
    exact ag_spliceSubgraph_connected G A (TB i) (J i) (hJ_verts_A i) (hJ_in_A i) (hJ_VA i)
      (hJ_conn i) (hTB_tree i).1 ((hTB_tree i).2.2 _ hsA_term)
  · intro i s hs
    unfold H ag_spliceSubgraph
    cases hAs : A s
    · simp only [hAs, Bool.false_eq_true, ↓reduceIte]
      exact (hTB_tree i).2.2 _ ((contractTerminals_iff A S _).mpr ⟨s, rfl, hs⟩)
    · simp only [hAs, ↓reduceIte]
      simp [J, S1, setInter, hAs, hs]
  · intro i j hij
    exact ag_spliceSubgraph_edgeDisjoint G A (hJ_in_A i) (hJ_in_A j) (hJ_VA i) (hJ_VA j)
      (hJ_disj i j hij) (hTB_disj i j hij)
  · -- Verify `TightUnusedAt G S L H` for BOTH `s ∈ B ∩ S` and `s ∈ A ∩ S`.
    intro s hSs hdeg_s
    cases hAs : A s
    · -- Case 1: `s ∈ B ∩ S` (`A s = false`). Transfer unused edges directly from `TB`.
      let s' := contractProj A s
      have hs'_term : contractTerminals A S s' = true :=
        (contractTerminals_iff A S s').mpr ⟨s, rfl, hSs⟩
      have hproj_eq : ∀ x : Fin n, (contractProj A x == s') = (x == s) := by
        intro x
        cases hAx : A x
        · cases h1 : (contractProj A x == s') <;> cases h2 : (x == s)
          · rfl
          · exfalso; rw [beq_iff_eq.mp h2, beq_self_eq_true] at h1; cases h1
          · exfalso
            have hx := contractProj_inj_outside A hAx hAs (beq_iff_eq.mp h1)
            rw [hx, beq_self_eq_true] at h2; cases h2
          · rfl
        · have hne1 : (contractProj A x == s') = false := by
            cases h : (contractProj A x == s')
            · rfl
            · exfalso
              have h1 := beq_iff_eq.mp h
              rw [contractProj_of_mem A hAx] at h1
              exact contractProj_ne_of_not_mem A hAs h1.symm
          have hne2 : (x == s) = false := by
            cases h : (x == s)
            · rfl
            · rw [beq_iff_eq.mp h, hAs] at hAx; cases hAx
          rw [hne1, hne2]
      have hdeg_s' : cutDeg (contractShore G A) s' = L := by
        unfold cutDeg
        rw [contractShore_cutSize G A, cutSize_congr G hproj_eq]
        exact hdeg_s
      have hun_TB := hTB_unused s' hs'_term hdeg_s'
      apply Nat.le_trans hun_TB
      apply ag_countP_le_of_inj (List.finRange (contractEdges G A).length) (List.finRange m) _ _
        (contractEdgeMap G A) (noDup_finRange _)
      · intro idx _ hidx
        have ⟨hcr', hnone⟩ := Bool.and_eq_true_iff.mp hidx
        let e := contractEdgeMap G A idx
        refine ⟨mem_finRange e, ?_⟩
        have hcr : G.crosses (fun x => x == s) e = true := by
          unfold Multigraph.crosses contractShore at hcr'
          change ((contractProj A (G.u e) == s') != (contractProj A (G.v e) == s')) = true at hcr'
          unfold Multigraph.crosses
          rwa [hproj_eq (G.u e), hproj_eq (G.v e)] at hcr'
        have hnot_used : (List.finRange k).any (fun i => (H i).edges e) = false := by
          cases hany : (List.finRange k).any (fun i => (H i).edges e)
          · rfl
          · exfalso
            have ⟨i, _, hHi⟩ := List.any_eq_true.mp hany
            unfold H ag_spliceSubgraph at hHi
            cases Bool.or_eq_true_iff.mp hHi with
            | inl hJe =>
              have ⟨hAu, hAv⟩ := hJ_in_A i e hJe
              have hi_s := ((crosses_singleton_true_iff G s e).mp hcr).1
              unfold isIncident at hi_s
              cases Bool.or_eq_true_iff.mp hi_s with
              | inl h => rw [beq_iff_eq.mp h, hAs] at hAu; cases hAu
              | inr h => rw [beq_iff_eq.mp h, hAs] at hAv; cases hAv
            | inr hBe =>
              have ⟨idx2, _, hi2⟩ := List.any_eq_true.mp hBe
              have ⟨heq2, hT2⟩ := Bool.and_eq_true_iff.mp hi2
              have hidx_eq : idx2 = idx := contractEdgeMap_inj G A (beq_iff_eq.mp heq2)
              subst idx2
              have ht : (List.finRange k).any (fun j => (TB j).edges idx) = true :=
                List.any_eq_true.mpr ⟨i, mem_finRange i, hT2⟩
              rw [ht] at hnone; cases hnone
        exact Bool.and_eq_true_iff.mpr ⟨hcr, by
          change !((List.finRange k).any (fun i => (H i).edges e)) = true
          rw [hnot_used]; rfl⟩
      · intro i1 _ i2 _ _ _ heq
        exact contractEdgeMap_inj G A heq
    · -- Case 2: `s ∈ A ∩ S` (`A s = true`). Bound used edges via `plan.unused_bound`.
      have hS1s : S1 s = true := by simp [S1, setInter, hAs, hSs]
      let v : Fin n' := findFin (vertsOf S1) s ((mem_vertsOf_iff S1 s).mpr hS1s)
      have hv_eq : toV v = s := getElem_findFin (vertsOf S1) s ((mem_vertsOf_iff S1 s).mpr hS1s)
      have hv_eq_raw : (vertsOf (setInter A S))[v.val]'v.isLt = s := hv_eq
      have hdeg_v : inst.vertexDeg v = L := by
        rw [extractChildAtom_vertexDeg G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused v, hv_eq_raw]
        exact hdeg_s
      have hsplit_s := countP_add_diff (G.crosses (fun x => x == s))
        (fun e => (List.finRange k).any (fun i => (H i).edges e)) (List.finRange m)
      change cutDeg G s = _ + _ at hsplit_s
      have hsplit_used := countP_add_diff
        (fun e => G.crosses (fun x => x == s) e && (List.finRange k).any (fun i => (H i).edges e))
        (G.crosses A) (List.finRange m)
      -- Part 2a: Used edges at `s` crossing `A` are bounded by `inst.bUsed v`.
      have hpart_cross : (List.finRange m).countP (fun e =>
          (G.crosses (fun x => x == s) e && (List.finRange k).any (fun i => (H i).edges e)) &&
          G.crosses A e) ≤ inst.bUsed v := by
        unfold ChildAtomInstance.bUsed
        have hsum_eq : listSum (List.finRange k) (fun i => inst.b2UsedAt i v) =
            listSum (List.finRange m) (fun e =>
              listSum (List.finRange k) (fun i => b2n (cutEdgesOfTree G A (TB i) e && isIncident G s e))) := by
          rw [ag_listSum_swap]
          apply ag_listSum_congr
          intro i _
          rw [extractChildAtom_b2UsedAt G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused i v, hv_eq_raw]
          exact (ag_listSum_b2n _ _).symm
        rw [hsum_eq, ← ag_listSum_b2n]
        apply ag_listSum_le
        intro e _
        cases hcr_s : G.crosses (fun x => x == s) e
        · simp [b2n]
        · cases hcr_A : G.crosses A e
          · simp [b2n]
          · simp only [Bool.true_and, Bool.and_true]
            have hi_s : isIncident G s e = true := ((crosses_singleton_true_iff G s e).mp hcr_s).1
            have hle1 := ag_b2n_any_le_listSum (fun i : Fin k => (H i).edges e) (List.finRange k)
            apply Nat.le_trans hle1
            apply ag_listSum_le
            intro i _
            cases hHi : (H i).edges e
            · simp [b2n]
            · unfold H ag_spliceSubgraph at hHi
              cases Bool.or_eq_true_iff.mp hHi with
              | inl hJe =>
                have ⟨hAu, hAv⟩ := hJ_in_A i e hJe
                unfold Multigraph.crosses at hcr_A
                rw [hAu, hAv] at hcr_A; cases hcr_A
              | inr hBe =>
                have ⟨idx, _, hi⟩ := List.any_eq_true.mp hBe
                have ⟨heq, hTi⟩ := Bool.and_eq_true_iff.mp hi
                have hFe : cutEdgesOfTree G A (TB i) e = true :=
                  (cutEdgesOfTree_iff G A (TB i) e).mpr ⟨hcr_A, idx, beq_iff_eq.mp heq, hTi⟩
                simp [b2n, hFe, hi_s]
      -- Part 2b: Used edges at `s` inside `G[A]` (`!G.crosses A e`) are bounded by
      -- `trimUsedH0 + usedQ + attachCount`.
      have hpart_in : (List.finRange m).countP (fun e =>
          (G.crosses (fun x => x == s) e && (List.finRange k).any (fun i => (H i).edges e)) &&
          !G.crosses A e) ≤
          trimUsedH0 inst plan.assign v + usedQ inst plan.assign v +
            attachCount inst plan.assign plan.attach v := by
        let predH0 : Fin M → Bool := fun h =>
          (inst.kind h).isH0Plus &&
          match plan.assign h with
          | some (_, a, b) => (a == v) || (b == v)
          | none => false
        let predUsedQ : Fin M → Bool := fun h =>
          (inst.kind h).isQEdge && inst.inc h v && (plan.assign h).isSome
        let predAttach : Fin M → Bool := fun h =>
          (inst.kind h).isQEdge && (plan.assign h).isNone && (plan.attach h == some v)
        have hdisj_sum : (List.finRange M).countP (fun h => (predH0 h || predUsedQ h) || predAttach h) =
            trimUsedH0 inst plan.assign v + usedQ inst plan.assign v +
              attachCount inst plan.assign plan.attach v := by
          rw [ag_countP_or3_disj predH0 predUsedQ predAttach
            (fun h hh => by
              have h1 := (Bool.and_eq_true_iff.mp hh).1
              cases hk' : inst.kind h <;> simp [AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge, predUsedQ, hk'] at h1 ⊢)
            (fun h hh => by
              have h1 := (Bool.and_eq_true_iff.mp hh).1
              cases hk' : inst.kind h <;> simp [AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge, predAttach, hk'] at h1 ⊢)
            (fun h hh => by
              have h1 := (Bool.and_eq_true_iff.mp hh).2
              cases hass : plan.assign h <;> simp [predAttach, hass] at h1 ⊢)]
          exact congrArg (fun x => x + usedQ inst plan.assign v + attachCount inst plan.assign plan.attach v)
            (countP_congr (List.finRange M) (fun h _ => by dsimp only [predH0]; cases plan.assign h <;> rfl))
        rw [← hdisj_sum]
        by_cases hM0 : M = 0
        · have hM_eq : (activeAtomEdges G S A).length = 0 := hM0
          have hz : (List.finRange m).countP (fun e =>
              (G.crosses (fun x => x == s) e && (List.finRange k).any (fun i => (H i).edges e)) &&
              !G.crosses A e) = 0 := by
            apply countP_eq_zero_of_false
            intro e
            cases h1 : ((G.crosses (fun x => x == s) e && (List.finRange k).any (fun i => (H i).edges e)) && !G.crosses A e)
            · rfl
            · exfalso
              have ⟨h1a, hncA⟩ := Bool.and_eq_true_iff.mp h1
              have hcr_s := (Bool.and_eq_true_iff.mp h1a).1
              have hi := ((crosses_singleton_true_iff G s e).mp hcr_s).1
              have hl := isLink_otherEndpoint hi
              have hAy : A (otherEndpoint G s e) = true := by
                have hc := crosses_of_isLink (X := A) hl
                rw [hAs] at hc
                cases hay : A (otherEndpoint G s e)
                · rw [hay] at hc; simp [hc] at hncA
                · rfl
              cases hSy : S (otherEndpoint G s e)
              · have hm := ag_mem_activeAtomEdges_inr G S A (otherEndpoint G s e) hAy hSy
                have ⟨h, _⟩ := exists_fin_getElem_of_mem hm
                have := h.isLt; omega
              · have hS1y : S1 (otherEndpoint G s e) = true := by simp [S1, setInter, hAy, hSy]
                have hSu : S1 (G.u e) = true := by
                  cases hl with | inl h => exact h.1.symm ▸ hS1s | inr h => exact h.1.symm ▸ hS1y
                have hSv : S1 (G.v e) = true := by
                  cases hl with | inl h => exact h.2.symm ▸ hS1y | inr h => exact h.2.symm ▸ hS1s
                have hm := ag_mem_activeAtomEdges_inl G S A e hSu hSv
                have ⟨h, _⟩ := exists_fin_getElem_of_mem hm
                have := h.isLt; omega
          omega
        · let dfltH : Fin M := ⟨0, by omega⟩
          let edgeToH : Fin m → Fin M := fun e =>
            if hcond : isIncident G s e = true ∧ A (otherEndpoint G s e) = true then
              let y := otherEndpoint G s e
              if hSy : S y = true then
                have hl := isLink_otherEndpoint hcond.1
                have hS1y : S1 y = true := Bool.and_eq_true_iff.mpr ⟨hcond.2, hSy⟩
                have hSu : S1 (G.u e) = true := by
                  cases hl with | inl h => exact h.1.symm ▸ hS1s | inr h => exact h.1.symm ▸ hS1y
                have hSv : S1 (G.v e) = true := by
                  cases hl with | inl h => exact h.2.symm ▸ hS1y | inr h => exact h.2.symm ▸ hS1s
                findFin act (.inl e) (ag_mem_activeAtomEdges_inl G S A e hSu hSv)
              else
                have hSyf : S y = false := by cases h : S y <;> simp_all
                findFin act (.inr y) (ag_mem_activeAtomEdges_inr G S A y hcond.2 hSyf)
            else
              dfltH
          have hedgeToH_spec : ∀ (e : Fin m) (hi : isIncident G s e = true) (hAy : A (otherEndpoint G s e) = true),
              let y := otherEndpoint G s e
              (S y = true → act[(edgeToH e).val]'(edgeToH e).isLt = .inl e) ∧
              (S y = false → act[(edgeToH e).val]'(edgeToH e).isLt = .inr y) := by
            intro e hi hAy
            dsimp only [edgeToH]
            have hcond : isIncident G s e = true ∧ A (otherEndpoint G s e) = true := ⟨hi, hAy⟩
            simp only [hcond]
            constructor
            · intro hSy
              simp only [hSy, ↓reduceDIte]
              exact getElem_findFin act (.inl e) _
            · intro hSy
              have hnf : ¬ (S (otherEndpoint G s e) = true) := by rw [hSy]; simp
              simp only [hnf]
              exact getElem_findFin act (.inr (otherEndpoint G s e)) _
          apply ag_countP_le_of_inj (List.finRange m) (List.finRange M) _ _ edgeToH (noDup_finRange m)
          · intro e _ he
            have ⟨h1a, hncA⟩ := Bool.and_eq_true_iff.mp he
            have ⟨hcr_s, hany⟩ := Bool.and_eq_true_iff.mp h1a
            have hi : isIncident G s e = true := ((crosses_singleton_true_iff G s e).mp hcr_s).1
            have hl := isLink_otherEndpoint hi
            have hAy : A (otherEndpoint G s e) = true := by
              have hc := crosses_of_isLink (X := A) hl
              rw [hAs] at hc
              cases hay : A (otherEndpoint G s e)
              · rw [hay] at hc; simp [hc] at hncA
              · rfl
            have ⟨hAu, hAv⟩ : A (G.u e) = true ∧ A (G.v e) = true := by
              cases hl with
              | inl h => exact ⟨h.1.symm ▸ hAs, h.2.symm ▸ hAy⟩
              | inr h => exact ⟨h.1.symm ▸ hAy, h.2.symm ▸ hAs⟩
            have ⟨i, _, hHi⟩ := List.any_eq_true.mp hany
            have hJe : (J i).edges e = true := by
              unfold H ag_spliceSubgraph at hHi
              cases Bool.or_eq_true_iff.mp hHi with
              | inl h => exact h
              | inr hBe =>
                exfalso
                have ⟨idx, _, hidx⟩ := List.any_eq_true.mp hBe
                have heq : contractEdgeMap G A idx = e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hidx).1
                have hnot := contractEdgeMap_mem G A idx
                rw [heq, hAu, hAv] at hnot; cases hnot
            have ⟨h', _, hh'⟩ := List.any_eq_true.mp hJe
            refine ⟨mem_finRange _, ?_⟩
            cases hSy : S (otherEndpoint G s e)
            · have ha := (hedgeToH_spec e hi hAy).2 hSy
              cases hact' : act[h'.val]'h'.isLt with
              | inl e' =>
                rw [hact'] at hh'
                have heq : e' = e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh').1
                subst e'
                have ⟨hu, hv⟩ := ag_activeAtomEdges_inl_mem G S A h' e hact'
                cases hl with
                | inl h1 => have := (Bool.and_eq_true_iff.mp hv).2; rw [h1.2, hSy] at this; cases this
                | inr h1 => have := (Bool.and_eq_true_iff.mp hu).2; rw [h1.1, hSy] at this; cases this
              | inr w' =>
                rw [hact'] at hh'
                have hSw' := (ag_activeAtomEdges_inr_mem G S A h' w' hact').2
                cases hass' : plan.assign h' with
                | some p =>
                  rcases p with ⟨c, a, b⟩
                  rw [hass'] at hh'
                  have ⟨_, hlnk⟩ := Bool.and_eq_true_iff.mp hh'
                  have ⟨x, hSx, hl_x, hx_ab⟩ : ∃ x, S x = true ∧ G.isLink e w' x ∧ (x = toV a ∨ x = toV b) := by
                    cases Bool.or_eq_true_iff.mp hlnk with
                    | inl h1 => exact ⟨toV a, htoV_S a, (isLinkBool_iff _ _ _ _).mp h1, Or.inl rfl⟩
                    | inr h1 => exact ⟨toV b, htoV_S b, (isLinkBool_iff _ _ _ _).mp h1, Or.inr rfl⟩
                  have hpair : w' = otherEndpoint G s e ∧ x = s := by
                    cases isLink_eq_pairs hl_x hl with
                    | inl h1 => rw [h1.1, hSs] at hSw'; cases hSw'
                    | inr h1 => exact ⟨h1.1, h1.2⟩
                  have hh_eq : edgeToH e = h' := getElem_inj_of_noDup hnd_act (ha.trans (hpair.1 ▸ hact').symm)
                  rw [hh_eq]
                  have hav_or_bv : a = v ∨ b = v := by
                    rcases hx_ab with rfl | rfl
                    · exact Or.inl (htoV_inj (hpair.2.trans hv_eq.symm))
                    · exact Or.inr (htoV_inj (hpair.2.trans hv_eq.symm))
                  cases hk' : inst.kind h' with
                  | h0_3 | h0_2 | i0_3 =>
                    simp [predH0, AtomEdgeKind.isH0Plus, hk', hass', hav_or_bv]
                  | qEdge _ =>
                    have hincv : inst.inc h' v = true :=
                      (extractChildAtom_inc_inr G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused h' w' hact' v).mpr
                        ⟨e, by rw [hv_eq_raw, hpair.1]; exact isLink_symm hl⟩
                    simp [predUsedQ, AtomEdgeKind.isQEdge, hk', hincv, hass']
                | none =>
                  rw [hass'] at hh'
                  have ⟨hq, hatt⟩ := Bool.and_eq_true_iff.mp hh'
                  have hqi : inst.kind h' = .qEdge i := (atomEdgeKind_beq_iff _ _).mp hq
                  cases hatt_eq : plan.attach h' with
                  | none => rw [hatt_eq] at hatt; cases hatt
                  | some x =>
                    rw [hatt_eq] at hatt
                    have hl_x := (isLinkBool_iff G e w' (toV x)).mp hatt
                    have hpair : w' = otherEndpoint G s e ∧ toV x = s := by
                      cases isLink_eq_pairs hl_x hl with
                      | inl h1 => rw [h1.1, hSs] at hSw'; cases hSw'
                      | inr h1 => exact ⟨h1.1, h1.2⟩
                    have hh_eq : edgeToH e = h' := getElem_inj_of_noDup hnd_act (ha.trans (hpair.1 ▸ hact').symm)
                    have hxv : x = v := htoV_inj (hpair.2.trans hv_eq.symm)
                    rw [hh_eq]
                    simp [predAttach, hqi, AtomEdgeKind.isQEdge, hass', hatt_eq, hxv]
            · have ha := (hedgeToH_spec e hi hAy).1 hSy
              cases hact' : act[h'.val]'h'.isLt with
              | inl e' =>
                rw [hact'] at hh'
                have ⟨heq_b, hrest⟩ := Bool.and_eq_true_iff.mp hh'
                have heq : e' = e := beq_iff_eq.mp heq_b
                subst e'
                cases hass' : plan.assign h' with
                | none => rw [hass'] at hrest; cases hrest
                | some p =>
                  rcases p with ⟨c, a, b⟩
                  have hh_eq : edgeToH e = h' := getElem_inj_of_noDup hnd_act (ha.trans hact'.symm)
                  rw [hh_eq]
                  have hk_inl : inst.kind h' = .h0_2 :=
                    extractChildAtom_kind_inl G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused h' e hact'
                  have hval := plan.valid_assign h' c a b hass'
                  have hab := hval.1
                  have hinca := hval.2.1
                  have hincb := hval.2.2.1
                  have hia := (extractChildAtom_inc_inl G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused h' e hact' a).mp hinca
                  have hib := (extractChildAtom_inc_inl G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused h' e hact' b).mp hincb
                  have hl_ab := ag_isLink_of_two_incidents (fun h => hab (htoV_inj h)) hia hib
                  have hav_or_bv : a = v ∨ b = v := by
                    cases ag_eq_of_incident_isLink hl_ab hi with
                    | inl h1 => exact Or.inl (htoV_inj (h1.symm.trans hv_eq.symm))
                    | inr h1 => exact Or.inr (htoV_inj (h1.symm.trans hv_eq.symm))
                  simp [predH0, hk_inl, AtomEdgeKind.isH0Plus, hass', hav_or_bv]
              | inr w' =>
                rw [hact'] at hh'
                have hSw' := (ag_activeAtomEdges_inr_mem G S A h' w' hact').2
                have hincw : isIncident G w' e = true := by
                  cases hass' : plan.assign h' with
                  | some p =>
                    rcases p with ⟨c, a, b⟩
                    rw [hass'] at hh'
                    cases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh').2 with
                    | inl h1 => exact ag_isIncident_of_isLink ((isLinkBool_iff _ _ _ _).mp h1)
                    | inr h1 => exact ag_isIncident_of_isLink ((isLinkBool_iff _ _ _ _).mp h1)
                  | none =>
                    rw [hass'] at hh'
                    cases ha' : plan.attach h' with
                    | none => rw [ha'] at hh'; simp at hh'
                    | some x =>
                      rw [ha'] at hh'
                      exact ag_isIncident_of_isLink ((isLinkBool_iff _ _ _ _).mp (Bool.and_eq_true_iff.mp hh').2)
                cases ag_eq_of_incident_isLink hl hincw with
                | inl h1 => rw [h1, hSs] at hSw'; cases hSw'
                | inr h1 => rw [h1, hSy] at hSw'; cases hSw'
          · intro e1 _ e2 _ he1 he2 heq
            have ⟨h1a, hnc1⟩ := Bool.and_eq_true_iff.mp he1
            have ⟨h2a, hnc2⟩ := Bool.and_eq_true_iff.mp he2
            have hi1 := ((crosses_singleton_true_iff G s e1).mp (Bool.and_eq_true_iff.mp h1a).1).1
            have hi2 := ((crosses_singleton_true_iff G s e2).mp (Bool.and_eq_true_iff.mp h2a).1).1
            have hAy1 : A (otherEndpoint G s e1) = true := by
              have hc := crosses_of_isLink (X := A) (isLink_otherEndpoint hi1)
              rw [hAs] at hc
              cases hay : A (otherEndpoint G s e1)
              · rw [hay] at hc; simp [hc] at hnc1
              · rfl
            have hAy2 : A (otherEndpoint G s e2) = true := by
              have hc := crosses_of_isLink (X := A) (isLink_otherEndpoint hi2)
              rw [hAs] at hc
              cases hay : A (otherEndpoint G s e2)
              · rw [hay] at hc; simp [hc] at hnc2
              · rfl
            have hact_eq : act[(edgeToH e1).val]'(edgeToH e1).isLt =
                act[(edgeToH e2).val]'(edgeToH e2).isLt := by rw [heq]
            cases hS1' : S (otherEndpoint G s e1) <;> cases hS2' : S (otherEndpoint G s e2)
            · rw [(hedgeToH_spec e1 hi1 hAy1).2 hS1', (hedgeToH_spec e2 hi2 hAy2).2 hS2'] at hact_eq
              have hy_eq : otherEndpoint G s e1 = otherEndpoint G s e2 := Sum.inr.inj hact_eq
              apply Classical.byContradiction
              intro hne
              have hl1 := isLink_symm (isLink_otherEndpoint hi1)
              have hl2 := isLink_symm (isLink_otherEndpoint hi2)
              rw [← hy_eq] at hl2
              exact hst.distNeighbors (otherEndpoint G s e1) hS1' e1 e2 s s hne hl1 hl2 rfl
            · rw [(hedgeToH_spec e1 hi1 hAy1).2 hS1', (hedgeToH_spec e2 hi2 hAy2).1 hS2'] at hact_eq
              cases hact_eq
            · rw [(hedgeToH_spec e1 hi1 hAy1).1 hS1', (hedgeToH_spec e2 hi2 hAy2).2 hS2'] at hact_eq
              cases hact_eq
            · rw [(hedgeToH_spec e1 hi1 hAy1).1 hS1', (hedgeToH_spec e2 hi2 hAy2).1 hS2'] at hact_eq
              exact Sum.inl.inj hact_eq
      have hbd := plan.unused_bound v hdeg_v
      change inst.bUsed v + trimUsedH0 inst plan.assign v + usedQ inst plan.assign v +
        attachCount inst plan.assign plan.attach v ≤ L - (k - 2) at hbd
      have hk_le_L : k - 2 ≤ L := by
        let pI03 : Fin M → Bool := fun h => match inst.kind h with | .i0_3 => true | _ => false
        let pI03Q : Fin M → Bool := fun h => match inst.kind h with | .i0_3 | .qEdge _ => true | _ => false
        have h1 : k - 2 ≤ listSum (List.finRange n') inst.b2FreeAt + (List.finRange M).countP pI03 :=
          Nat.le_trans inst.unused_t0_ge (Nat.le_of_eq
            (congrArg (listSum (List.finRange n') inst.b2FreeAt + ·)
              (countP_congr (List.finRange M) (fun h _ => by dsimp only [pI03]; cases inst.kind h <;> rfl))))
        have h2 : listSum (List.finRange n') (fun x =>
              inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x)) +
            (List.finRange M).countP pI03Q = L :=
          (congrArg (listSum (List.finRange n') (fun x =>
              inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x)) + ·)
            (countP_congr (List.finRange M) (fun h _ => by dsimp only [pI03Q]; cases inst.kind h <;> rfl))).trans inst.deg_t0_eq
        have hle1 : listSum (List.finRange n') inst.b2FreeAt ≤
            listSum (List.finRange n') (fun x =>
              inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x)) :=
          ag_listSum_le _ (fun _ _ => Nat.le_add_right _ _)
        have hle2 : (List.finRange M).countP pI03 ≤ (List.finRange M).countP pI03Q :=
          countP_le_of_imp _ _ (fun h hh => by
            dsimp only [pI03, pI03Q] at hh ⊢
            cases hk' : inst.kind h <;> simp [hk'] at hh ⊢) _
        omega
      omega

/-! ## 6. Master Inductive Packing Theorem (Claims B & C Entry Point) -/

/-- Root atom packing interface (Lemma 3.3, valid for all `k ≥ 3`, `4 * k ≤ L`). -/
def RootAtomSolverHyp (k L : Nat) : Prop :=
  ∀ (n' M : Nat) (inst : RootAtomInstance L n' M),
    3 ≤ n' → Nonempty (RootAtomSolution k L n' M inst)

/-- Child atom packing interface for `m_a ≥ 4` (`n' = |S'| ≥ 3`)
    (Section 4 for Claim B; Simplified Section 5 for Claim C). -/
def ChildAtomSolverHyp (k L : Nat) : Prop :=
  ∀ (n' M : Nat) (inst : ChildAtomInstance k L n' M),
    3 ≤ n' → Nonempty (ChildAtomSolution k L n' M inst)

private theorem setCard_contractTerminals_lt {n : Nat} (A S : Fin n → Bool)
    (h2 : 2 ≤ setCard (setInter A S)) :
    setCard (contractTerminals A S) < setCard S :=
  setCard_contractTerminals_lt_bc A S h2

private theorem solveChildAtom_of_eq_two {k L n' M : Nat}
    (hk : 3 ≤ k) (hL : 4 * k - 5 ≤ L) (h2 : n' = 2)
    (inst : ChildAtomInstance k L n' M) :
    Nonempty (ChildAtomPlan k L n' M inst) := by
  subst h2
  exact solveThreePortAtom hk hL inst

/-- **Master Strengthened Inductive Packing Theorem (Claims B & C)**:
Given a root-atom solver (`Lemma 3.3`) and an `n' ≥ 3` child-atom solver (`Section 4` / `Section 5`),
proves `HasTightUnusedSteinerPacking G S k L` for all finite multigraphs `G` and nonempty
terminal sets `S` with `λ_G(S) ≥ L` (where `3 ≤ k` and `4 * k ≤ L`). -/
theorem tightUnusedPacking_of_solvers (k L : Nat)
    (hk : 3 ≤ k) (hL : 4 * k ≤ L)
    (hroot : RootAtomSolverHyp k L)
    (hchild : ChildAtomSolverHyp k L)
    (n m : Nat) (G : Multigraph n m) (S : Fin n → Bool)
    (hS : NonemptySet S) (hconn : TermEdgeConnAtLeast G S L) :
    HasTightUnusedSteinerPacking G S k L := by
  suffices hmain : ∀ sCard : Nat, ∀ sz : Nat,
      ∀ (n m : Nat) (G : Multigraph n m) (S : Fin n → Bool),
        setCard S = sCard → n + m = sz →
        NonemptySet S → TermEdgeConnAtLeast G S L →
        HasTightUnusedSteinerPacking G S k L from
    hmain (setCard S) (n + m) n m G S rfl rfl hS hconn
  intro sCard
  induction sCard using Nat.strongRecOn with
  | ind sCard ihS =>
    intro sz
    induction sz using Nat.strongRecOn with
    | ind sz ihNM =>
      intro n m G S hsCard hsz hS hconn
      apply Classical.byContradiction
      intro hnoPack
      have hMin : IsMinCounterexampleBC k L G S := {
        nonempty := hS
        conn := hconn
        noPack := hnoPack
        ihS := fun n' m' G' S' hlt hS' hconn' =>
          ihS (setCard S') (hsCard ▸ hlt) (n' + m') n' m' G' S' rfl rfl hS' hconn'
        ihNM := fun n' m' G' S' heq hlt hS' hconn' =>
          ihNM (n' + m') (hsz ▸ hlt) n' m' G' S' (heq.trans hsCard) rfl hS' hconn'
      }
      have hst : MinCEStructure k L G S := minCE_structure hk (by omega) hMin
      cases Classical.em (∃ A : Fin n → Bool, IsNontrivialTightCut G S L A) with
      | inr hno =>
        have hindep := minCE_no_nontrivial_indep hst hno
        have hn3 : 3 ≤ (vertsOf S).length := by
          rw [inducedSubgraph_verts_eq]; exact hst.three_le_S
        have ⟨sol⟩ := hroot _ _ (extractRootAtom G S hconn hst hindep) hn3
        exact hnoPack (rootAtom_packing_lift G S hconn hst hindep sol)
      | inl hex =>
        have ⟨A, hA, hmin⟩ := exists_min_nontrivial_tight_cut G S L hex
        have hlt_S : setCard (contractTerminals A S) < setCard S :=
          setCard_contractTerminals_lt A S hA.1
        have hS_B : NonemptySet (contractTerminals A S) := contractShore_nonempty A S hS
        have hconn_B : TermEdgeConnAtLeast (contractShore G A) (contractTerminals A S) L :=
          contractShore_termEdgeConn G A S L hconn
        have ⟨TB, hTB_tree, hTB_disj, hTB_unused⟩ :=
          hMin.ihS _ _ (contractShore G A) (contractTerminals A S) hlt_S hS_B hconn_B
        let inst := extractChildAtom G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused
        have hn2 : 2 ≤ (vertsOf (setInter A S)).length := by
          rw [inducedSubgraph_verts_eq]; exact hA.1
        by_cases h3 : 3 ≤ (vertsOf (setInter A S)).length
        · have ⟨sol⟩ := hchild _ _ inst h3
          have ⟨plan⟩ := childAtomPlan_of_solution sol
          exact hnoPack (gluing_of_childAtomPlan G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused plan)
        · have h2 : (vertsOf (setInter A S)).length = 2 := by omega
          have ⟨plan⟩ := solveChildAtom_of_eq_two hk (by omega) h2 inst
          exact hnoPack (gluing_of_childAtomPlan G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused plan)

/-- **Master Steiner Tree Packing Theorem (Claims B & C)**:
Produces `SteinerPackingStmt k L` directly from `RootAtomSolverHyp k L` and `ChildAtomSolverHyp k L`. -/
theorem steinerPacking_of_solvers (k L : Nat)
    (hk : 3 ≤ k) (hL : 4 * k ≤ L)
    (hroot : RootAtomSolverHyp k L)
    (hchild : ChildAtomSolverHyp k L) :
    SteinerPackingStmt k L :=
  fun n m G S hS hconn =>
    hasSteinerTreePacking_of_tightUnused
      (tightUnusedPacking_of_solvers k L hk hL hroot hchild n m G S hS hconn)

end Kriesell
