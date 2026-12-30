/-
  Kriesell/GenHyperPacking.lean (prototype: work/WS3_GenHyperPacking_Proto.lean)
  General-`r` Lorea Hypergraphic Matroid Union:
  - Direct `Bool → Fin r` generalization of `Kriesell/HyperPacking.lean`
  - Proves Matroid axioms for `loreaUnionMatroid` (and `loreaMatroid` at `r = 1`)
  - Exact partition min-max rank formula & Edmonds Matroid Union rank formula
  - Direct partition-form polymatroid dominance `(EU)` over `Kriesell.Q`
  - Base decomposition into `r` hyperedge-ID-disjoint trimmed spanning trees
  - Computable partition meet `meetPart` and coarsening-equality lemma

  Pure Lean 4.37.0 core (`Init` + frozen `GraphOps`, `HyperPacking` + `Rat`, `Matroid`):
  ZERO Mathlib, ZERO external dependencies, ZERO `sorry`, ZERO custom axioms.
-/

import Kriesell.GraphOps
import Kriesell.HyperPacking
import Kriesell.Rat
import Kriesell.Matroid

namespace Kriesell

open KriesellPilot

/-! ## 1. Public Crossing, Partition Meet, and Trimmed-Tree Specifications -/

def eCross1 {n m : Nat} (inc : Fin m → Fin n → Bool) (X : Fin m → Bool)
    (p : Fin n → Fin n) : Nat :=
  (List.finRange m).countP (fun h => X h && crossesPart inc p h)

def crossesAny {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool)
    (p : Fin r → Fin N → Fin N) (h : Fin m) : Bool :=
  (List.finRange r).any (fun c => crossesPart (inc c) (p c) h)

def eCross {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool)
    (X : Fin m → Bool) (p : Fin r → Fin N → Fin N) : Nat :=
  (List.finRange m).countP (fun h => X h && crossesAny inc p h)

/-- Connectedness restricted to vertices `{0, ..., n - 1}` inside `Fin N`. -/
def TrimConnectedOn {N m : Nat} (n : Nat) (_hn : n ≤ N)
    (T : List (Fin m × Fin N × Fin N)) : Prop :=
  ∀ x y : Fin N, x.val < n → y.val < n → TrimReach T x y

/-- Extend a partition on `Fin n` to `Fin N` by fixing vertices `≥ n`. -/
def extendPart {n N : Nat} (hle : n ≤ N) (q : Fin n → Fin n) (x : Fin N) : Fin N :=
  if hx : x.val < n then
    ⟨(q ⟨x.val, hx⟩).val, Nat.lt_of_lt_of_le (q ⟨x.val, hx⟩).isLt hle⟩
  else x

/-- `A : Fin m → Bool` is independent in the union of `r` Lorea hypergraphic matroids
`inc : Fin r → Fin m → Fin N → Bool` iff `A` decomposes into `r` pairwise hyperedge-ID-disjoint
trimmed forests `T : Fin r → List (Fin m × Fin N × Fin N)`. -/
def UnionIndep {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool)
    (A : Fin m → Bool) : Prop :=
  ∃ T : Fin r → List (Fin m × Fin N × Fin N),
    (∀ c : Fin r, ∀ e ∈ T c,
      inc c e.1 e.2.1 = true ∧ inc c e.1 e.2.2 = true ∧ e.2.1 ≠ e.2.2) ∧
    (∀ c : Fin r, NoDup ((T c).map Prod.fst)) ∧
    (∀ c1 c2 : Fin r, c1 ≠ c2 → ∀ e1 ∈ T c1, ∀ e2 ∈ T c2, e1.1 ≠ e2.1) ∧
    (∀ c : Fin r, TrimAcyclic (T c)) ∧
    (∀ h : Fin m, A h = true ↔ ∃ c : Fin r, h ∈ (T c).map Prod.fst)

/-! ## 2. Private Utilities (List, `NoDup`, `delElem`, `countP`, `sumFin`) -/

private noncomputable def gPropBool (p : Prop) : Bool :=
  match Classical.propDecidable p with
  | .isTrue _ => true
  | .isFalse _ => false

private theorem gPropBool_eq_true (p : Prop) : gPropBool p = true ↔ p := by
  unfold gPropBool
  cases Classical.propDecidable p with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hc => (by cases hc), fun hp => absurd hp h⟩

private theorem gPropBool_eq_false (p : Prop) : gPropBool p = false ↔ ¬ p := by
  unfold gPropBool
  cases Classical.propDecidable p with
  | isTrue h => exact ⟨fun hc => (by cases hc), fun hnp => absurd h hnp⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

private theorem g_exists_max_of_bounded {α : Type u} (P : α → Prop) (f : α → Nat) :
    ∀ B : Nat, (∃ a, P a) → (∀ a, P a → f a ≤ B) →
      ∃ a, P a ∧ ∀ b, P b → f b ≤ f a
  | 0, ⟨a0, ha0⟩, hB =>
    ⟨a0, ha0, fun b hb => by have := hB b hb; omega⟩
  | B + 1, h0, hB => by
    cases Classical.em (∃ a, P a ∧ f a = B + 1) with
    | inl hex =>
      have ⟨a, ha, hfa⟩ := hex
      exact ⟨a, ha, fun b hb => by have := hB b hb; omega⟩
    | inr hno =>
      apply g_exists_max_of_bounded P f B h0
      intro a ha
      have hle := hB a ha
      have hne : f a ≠ B + 1 := fun heq => hno ⟨a, ha, heq⟩
      omega

private theorem g_exists_min_nat_aux (P : Nat → Prop) :
    ∀ k : Nat, (∃ m, m ≤ k ∧ P m) → ∃ m, P m ∧ ∀ j, j < m → ¬ P j
  | 0, ⟨m, hm, hPm⟩ =>
    ⟨0, by
      have hm0 : m = 0 := by omega
      subst hm0
      exact hPm,
     fun j hj => by omega⟩
  | k + 1, ⟨m, hm, hPm⟩ => by
    cases Classical.em (∃ r, r ≤ k ∧ P r) with
    | inl hex => exact g_exists_min_nat_aux P k hex
    | inr hno =>
      have hmk : m = k + 1 := by
        cases Nat.lt_or_ge m (k + 1) with
        | inl hlt => exact absurd ⟨m, by omega, hPm⟩ hno
        | inr hge => omega
      subst hmk
      exact ⟨k + 1, hPm, fun j hj hPj => hno ⟨j, by omega, hPj⟩⟩

private theorem g_exists_min_nat (P : Nat → Prop) (h : ∃ k, P k) :
    ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  have ⟨k, hk⟩ := h
  exact g_exists_min_nat_aux P k ⟨k, Nat.le_refl k, hk⟩

private theorem g_bool_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

private theorem g_fin_bne_iff {n : Nat} (a b : Fin n) : (a != b) = true ↔ a ≠ b := by
  unfold bne
  cases h : (a == b)
  · refine ⟨fun _ hab => ?_, fun _ => rfl⟩
    have ht : (a == b) = true := beq_iff_eq.mpr hab
    rw [ht] at h; cases h
  · refine ⟨fun hc => (by cases hc), fun hne => absurd (beq_iff_eq.mp h) hne⟩

private theorem g_mem_cons_iff {α : Type u} {x a : α} {l : List α} :
    x ∈ a :: l ↔ x = a ∨ x ∈ l := by
  constructor
  · intro h; cases h with | head => exact Or.inl rfl | tail _ hm => exact Or.inr hm
  · intro h; cases h with | inl heq => subst heq; exact List.Mem.head _ | inr hm => exact List.Mem.tail _ hm

private theorem g_mem_append_iff {α : Type u} {x : α} :
    ∀ {l1 l2 : List α}, x ∈ l1 ++ l2 ↔ x ∈ l1 ∨ x ∈ l2
  | [], _ => ⟨fun h => Or.inr h, fun h => by cases h with | inl h1 => cases h1 | inr h2 => exact h2⟩
  | a :: l1, l2 => by
    have ih := g_mem_append_iff (x := x) (l1 := l1) (l2 := l2)
    constructor
    · intro h
      cases g_mem_cons_iff.mp h with
      | inl heq => exact Or.inl (g_mem_cons_iff.mpr (Or.inl heq))
      | inr htail =>
        cases ih.mp htail with
        | inl h1 => exact Or.inl (g_mem_cons_iff.mpr (Or.inr h1))
        | inr h2 => exact Or.inr h2
    · intro h
      cases h with
      | inl h1 =>
        cases g_mem_cons_iff.mp h1 with
        | inl heq => exact g_mem_cons_iff.mpr (Or.inl heq)
        | inr h1' => exact g_mem_cons_iff.mpr (Or.inr (ih.mpr (Or.inl h1')))
      | inr h2 => exact g_mem_cons_iff.mpr (Or.inr (ih.mpr (Or.inr h2)))

private theorem g_mem_map_iff {α : Type u} {β : Type v} {f : α → β} {y : β} :
    ∀ {l : List α}, y ∈ l.map f ↔ ∃ x, x ∈ l ∧ f x = y
  | [] => ⟨fun h => (nomatch h), fun ⟨_, hx, _⟩ => nomatch hx⟩
  | a :: l => by
    have ih := g_mem_map_iff (f := f) (y := y) (l := l)
    constructor
    · intro h
      cases g_mem_cons_iff.mp h with
      | inl heq => exact ⟨a, List.Mem.head _, heq.symm⟩
      | inr htail =>
        have ⟨x, hx, hfx⟩ := ih.mp htail
        exact ⟨x, List.Mem.tail _ hx, hfx⟩
    · intro ⟨x, hx, hfx⟩
      cases g_mem_cons_iff.mp hx with
      | inl heq => subst heq; subst hfx; exact List.Mem.head _
      | inr htail => exact List.Mem.tail _ (ih.mpr ⟨x, htail, hfx⟩)

private theorem g_mem_iff_append {α : Type u} {a : α} :
    ∀ {l : List α}, a ∈ l ↔ ∃ l1 l2, l = l1 ++ a :: l2
  | [] => ⟨fun h => (nomatch h), fun ⟨l1, _, h⟩ => by cases l1 <;> cases h⟩
  | x :: xs => by
    have ih := g_mem_iff_append (a := a) (l := xs)
    constructor
    · intro h
      cases g_mem_cons_iff.mp h with
      | inl heq => subst heq; exact ⟨[], xs, rfl⟩
      | inr htail =>
        have ⟨l1, l2, hxs⟩ := ih.mp htail
        exact ⟨x :: l1, l2, congrArg (x :: ·) hxs⟩
    · intro ⟨l1, l2, h⟩
      cases l1 with
      | nil => injection h with h1 _; subst h1; exact List.Mem.head _
      | cons _ ys => injection h with _ h2; exact List.Mem.tail _ (ih.mpr ⟨ys, l2, h2⟩)

private theorem g_filter_eq_append {α : Type u} (p : α → Bool) :
    ∀ (l a1 a2 : List α), l.filter p = a1 ++ a2 →
      ∃ b1 b2, l = b1 ++ b2 ∧ b1.filter p = a1 ∧ b2.filter p = a2
  | [], a1, a2, h => by
    cases a1 with
    | nil => cases a2 with | nil => exact ⟨[], [], rfl, rfl, rfl⟩ | cons _ _ => cases h
    | cons _ _ => cases h
  | x :: xs, a1, a2, h => by
    cases hpx : p x
    · simp [hpx] at h
      have ⟨b1, b2, hxs, hb1, hb2⟩ := g_filter_eq_append p xs a1 a2 h
      exact ⟨x :: b1, b2, congrArg (x :: ·) hxs, by simp [hpx, hb1], hb2⟩
    · simp [hpx] at h
      cases a1 with
      | nil => exact ⟨[], x :: xs, rfl, rfl, by simp [hpx, h]⟩
      | cons y ys =>
        injection h with hxy hrest
        subst hxy
        have ⟨b1, b2, hxs, hb1, hb2⟩ := g_filter_eq_append p xs ys a2 hrest
        exact ⟨x :: b1, b2, congrArg (x :: ·) hxs, by simp [hpx, hb1], hb2⟩

private theorem g_filter_eq_cons {α : Type u} (p : α → Bool) :
    ∀ (l : List α) (x : α) (rest : List α), l.filter p = x :: rest →
      ∃ b1 b2, l = b1 ++ x :: b2 ∧ b1.filter p = [] ∧ b2.filter p = rest
  | [], _, _, h => by cases h
  | a :: xs, x, rest, h => by
    cases hpa : p a
    · simp [hpa] at h
      have ⟨b1, b2, hxs, hb1, hb2⟩ := g_filter_eq_cons p xs x rest h
      exact ⟨a :: b1, b2, congrArg (a :: ·) hxs, by simp [hpa, hb1], hb2⟩
    · simp [hpa] at h
      have ⟨hax, hrest⟩ := h
      subst hax
      exact ⟨[], xs, rfl, rfl, hrest⟩

private theorem g_filter_split2 {α : Type u} (p : α → Bool) (l a1 a2 a3 : List α) (x y : α)
    (h : l.filter p = a1 ++ (x :: (a2 ++ (y :: a3)))) :
    ∃ b1 b2 b3, l = b1 ++ (x :: (b2 ++ (y :: b3))) := by
  have ⟨c1, c2, hc, _, hc2⟩ := g_filter_eq_append p l a1 (x :: (a2 ++ (y :: a3))) h
  have ⟨d1, d2, hd, _, hd2⟩ := g_filter_eq_cons p c2 x (a2 ++ (y :: a3)) hc2
  have ⟨e1, e2, he, _, he2⟩ := g_filter_eq_append p d2 a2 (y :: a3) hd2
  have ⟨f1, f2, hf, _, _⟩ := g_filter_eq_cons p e2 y a3 he2
  refine ⟨c1 ++ d1, e1 ++ f1, f2, ?_⟩
  rw [hc, hd, he, hf]
  simp only [List.append_assoc]

private def gRev {α : Type u} : List α → List α
  | [] => []
  | a :: l => gRev l ++ [a]

private theorem gRev_append {α : Type u} :
    ∀ (l1 l2 : List α), gRev (l1 ++ l2) = gRev l2 ++ gRev l1
  | [], l2 => by simp [gRev]
  | a :: l1, l2 => by
    change gRev (l1 ++ l2) ++ [a] = gRev l2 ++ (gRev l1 ++ [a])
    rw [gRev_append l1 l2, List.append_assoc]

private theorem gRev_rev {α : Type u} : ∀ (l : List α), gRev (gRev l) = l
  | [] => rfl
  | a :: l => by
    change gRev (gRev l ++ [a]) = a :: l
    rw [gRev_append, gRev_rev l]; rfl

private theorem g_mem_rev_iff {α : Type u} {x : α} : ∀ {l : List α}, x ∈ gRev l ↔ x ∈ l
  | [] => ⟨fun h => h, fun h => h⟩
  | a :: l => by
    have ih := g_mem_rev_iff (x := x) (l := l)
    change x ∈ gRev l ++ [a] ↔ x ∈ a :: l
    constructor
    · intro h
      cases g_mem_append_iff.mp h with
      | inl h1 => exact List.Mem.tail _ (ih.mp h1)
      | inr h2 =>
        cases g_mem_cons_iff.mp h2 with
        | inl heq => subst heq; exact List.Mem.head _
        | inr hc => cases hc
    · intro h
      cases g_mem_cons_iff.mp h with
      | inl heq => subst heq; exact g_mem_append_iff.mpr (Or.inr (List.Mem.head _))
      | inr h1 => exact g_mem_append_iff.mpr (Or.inl (ih.mpr h1))

private theorem g_map_rev {α : Type u} {β : Type v} (f : α → β) :
    ∀ (l : List α), (gRev l).map f = gRev (l.map f)
  | [] => rfl
  | a :: l => by
    change (gRev l ++ [a]).map f = gRev (l.map f) ++ [f a]
    rw [List.map_append, g_map_rev f l]; rfl

private def gConcatMap {α : Type u} {β : Type v} (f : α → List β) : List α → List β
  | [] => []
  | a :: l => f a ++ gConcatMap f l

private theorem g_mem_concatMap_iff {α : Type u} {β : Type v} {f : α → List β} {y : β} :
    ∀ {l : List α}, y ∈ gConcatMap f l ↔ ∃ x, x ∈ l ∧ y ∈ f x
  | [] => ⟨fun h => (nomatch h), fun ⟨_, hx, _⟩ => nomatch hx⟩
  | a :: l => by
    have ih := g_mem_concatMap_iff (f := f) (y := y) (l := l)
    change y ∈ f a ++ gConcatMap f l ↔ ∃ x, x ∈ a :: l ∧ y ∈ f x
    rw [g_mem_append_iff, ih]
    constructor
    · intro h
      cases h with
      | inl h1 => exact ⟨a, List.Mem.head _, h1⟩
      | inr h2 =>
        have ⟨x, hx, hy⟩ := h2
        exact ⟨x, List.Mem.tail _ hx, hy⟩
    · intro ⟨x, hx, hy⟩
      cases g_mem_cons_iff.mp hx with
      | inl heq => subst heq; exact Or.inl hy
      | inr htail => exact Or.inr ⟨x, htail, hy⟩

private def gMemBool {α : Type u} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | x :: xs => if x = a then true else gMemBool a xs

private theorem gMemBool_eq_true {α : Type u} [DecidableEq α] (a : α) :
    ∀ (l : List α), gMemBool a l = true ↔ a ∈ l
  | [] => ⟨fun h => (nomatch h), fun h => nomatch h⟩
  | x :: xs => by
    have ih := gMemBool_eq_true a xs
    unfold gMemBool
    cases decEq x a with
    | isTrue hxa =>
      rw [ite_eq_left hxa]; subst hxa
      exact ⟨fun _ => List.Mem.head _, fun _ => rfl⟩
    | isFalse hxa =>
      rw [ite_eq_right hxa, ih, g_mem_cons_iff]
      exact ⟨fun h => Or.inr h, fun h => by
        cases h with
        | inl hax => exact absurd hax.symm hxa
        | inr hm => exact hm⟩

private theorem gMemBool_eq_false {α : Type u} [DecidableEq α] (a : α) (l : List α) :
    gMemBool a l = false ↔ a ∉ l := by
  cases h : gMemBool a l
  · exact ⟨fun _ hm => (by have ht := (gMemBool_eq_true a l).mpr hm; rw [ht] at h; cases h), fun _ => rfl⟩
  · exact ⟨fun hc => (nomatch hc), fun hnm => absurd ((gMemBool_eq_true a l).mp h) hnm⟩

private theorem g_delElem_cons {α : Type u} [DecidableEq α] (a x : α) (xs : List α) :
    delElem a (x :: xs) = if x = a then delElem a xs else x :: delElem a xs := rfl

private theorem g_mem_delElem_iff {α : Type u} [DecidableEq α] {a x : α} :
    ∀ {l : List α}, x ∈ delElem a l ↔ x ∈ l ∧ x ≠ a
  | [] => ⟨fun h => (nomatch h), fun ⟨h, _⟩ => nomatch h⟩
  | y :: ys => by
    have ih := g_mem_delElem_iff (a := a) (x := x) (l := ys)
    rw [g_delElem_cons]
    cases decEq y a with
    | isTrue hya =>
      rw [ite_eq_left hya, ih, g_mem_cons_iff]; subst hya
      exact ⟨fun ⟨hm, hne⟩ => ⟨Or.inr hm, hne⟩, fun ⟨hm, hne⟩ => by
        cases hm with | inl heq => exact absurd heq hne | inr hm' => exact ⟨hm', hne⟩⟩
    | isFalse hya =>
      rw [ite_eq_right hya, g_mem_cons_iff, g_mem_cons_iff, ih]
      constructor
      · intro h
        cases h with
        | inl heq => subst heq; exact ⟨Or.inl rfl, hya⟩
        | inr h2 =>
          have ⟨hm, hne⟩ := h2
          exact ⟨Or.inr hm, hne⟩
      · intro ⟨hm, hne⟩
        cases hm with | inl heq => exact Or.inl heq | inr hm' => exact Or.inr ⟨hm', hne⟩

private theorem g_delElem_of_not_mem {α : Type u} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∉ l → delElem a l = l
  | [], _ => rfl
  | y :: ys, h => by
    have hya : y ≠ a := fun heq => h (g_mem_cons_iff.mpr (Or.inl heq.symm))
    have hys : a ∉ ys := fun hm => h (g_mem_cons_iff.mpr (Or.inr hm))
    rw [g_delElem_cons, ite_eq_right hya, g_delElem_of_not_mem hys]

private theorem g_nodup_delElem {α : Type u} [DecidableEq α] {a : α} :
    ∀ {l : List α}, NoDup l → NoDup (delElem a l)
  | [], .nil => .nil
  | y :: ys, .cons hy hnd => by
    rw [g_delElem_cons]
    cases decEq y a with
    | isTrue hya => rw [ite_eq_left hya]; exact g_nodup_delElem hnd
    | isFalse hya =>
      rw [ite_eq_right hya]
      exact .cons (fun hm => hy (g_mem_delElem_iff.mp hm).1) (g_nodup_delElem hnd)

private theorem g_length_delElem_le {α : Type u} [DecidableEq α] (a : α) :
    ∀ (l : List α), (delElem a l).length ≤ l.length
  | [] => Nat.le_refl 0
  | y :: ys => by
    have ih := g_length_delElem_le a ys
    rw [g_delElem_cons]
    cases decEq y a with
    | isTrue hya => rw [ite_eq_left hya]; change (delElem a ys).length ≤ ys.length + 1; omega
    | isFalse hya => rw [ite_eq_right hya]; change (delElem a ys).length + 1 ≤ ys.length + 1; omega

private theorem g_length_delElem_lt_of_mem {α : Type u} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (delElem a l).length + 1 ≤ l.length
  | [], h => nomatch h
  | y :: ys, h => by
    rw [g_delElem_cons]
    cases decEq y a with
    | isTrue hya =>
      rw [ite_eq_left hya]
      have hle := g_length_delElem_le a ys
      change (delElem a ys).length + 1 ≤ ys.length + 1; omega
    | isFalse hya =>
      rw [ite_eq_right hya]
      have hys : a ∈ ys := by
        cases g_mem_cons_iff.mp h with
        | inl heq => exact absurd heq.symm hya
        | inr hm => exact hm
      have ih := g_length_delElem_lt_of_mem hys
      change (delElem a ys).length + 1 + 1 ≤ ys.length + 1; omega

private theorem g_nodup_map_of_inj {α : Type u} {β : Type v} (f : α → β) :
    ∀ {l : List α}, NoDup l →
      (∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) →
      NoDup (l.map f)
  | [], .nil, _ => .nil
  | a :: l, .cons ha hnd, hinj => by
    refine .cons ?_ (g_nodup_map_of_inj f hnd (fun x hx y hy hxy =>
      hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy))
    intro hm
    have ⟨x, hx, hfx⟩ := g_mem_map_iff.mp hm
    have hxa : x = a := hinj x (List.Mem.tail _ hx) a (List.Mem.head _) hfx
    subst hxa; exact ha hx

private theorem g_nodup_filter_map {α : Type u} {β : Type v} (f : α → β) (p : α → Bool) :
    ∀ {l : List α}, NoDup (l.map f) → NoDup ((l.filter p).map f)
  | [], _ => .nil
  | a :: l, .cons hfa hnd => by
    cases hp : p a
    · simp [hp]; exact g_nodup_filter_map f p hnd
    · simp [hp]
      refine .cons ?_ (g_nodup_filter_map f p hnd)
      intro hm
      have ⟨x, hx, hfx⟩ := g_mem_map_iff.mp hm
      exact hfa (g_mem_map_iff.mpr ⟨x, (List.mem_filter.mp hx).1, hfx⟩)

private theorem g_nodup_append {α : Type u} :
    ∀ {l1 l2 : List α}, NoDup l1 → NoDup l2 → (∀ x, x ∈ l1 → x ∉ l2) → NoDup (l1 ++ l2)
  | [], _, .nil, h2, _ => h2
  | a :: l1, l2, .cons ha h1, h2, hdisj => by
    refine .cons ?_ (g_nodup_append h1 h2 (fun x hx => hdisj x (List.Mem.tail _ hx)))
    intro hm
    cases g_mem_append_iff.mp hm with
    | inl h1m => exact ha h1m
    | inr h2m => exact hdisj a (List.Mem.head _) h2m

private theorem g_nodup_rev {α : Type u} : ∀ {l : List α}, NoDup l → NoDup (gRev l)
  | [], .nil => .nil
  | a :: l, .cons ha hnd => by
    change NoDup (gRev l ++ [a])
    refine g_nodup_append (g_nodup_rev hnd) (.cons (fun h => by cases h) .nil) ?_
    intro x hx hxa
    cases g_mem_cons_iff.mp hxa with
    | inl heq => subst heq; exact ha (g_mem_rev_iff.mp hx)
    | inr hc => cases hc

private theorem g_inj_of_nodup_map {α : Type u} {β : Type v} {f : α → β} :
    ∀ {l : List α}, NoDup (l.map f) →
      ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b
  | [], _, _, ha, _, _, _ => nomatch ha
  | x :: xs, .cons hfx hnd, a, ha, b, hb, hfab => by
    cases g_mem_cons_iff.mp ha with
    | inl hax =>
      subst hax
      cases g_mem_cons_iff.mp hb with
      | inl hbx => exact hbx.symm
      | inr hbxs => exact absurd (g_mem_map_iff.mpr ⟨b, hbxs, hfab.symm⟩) hfx
    | inr haxs =>
      cases g_mem_cons_iff.mp hb with
      | inl hbx => subst hbx; exact absurd (g_mem_map_iff.mpr ⟨a, haxs, hfab⟩) hfx
      | inr hbxs => exact g_inj_of_nodup_map hnd a haxs b hbxs hfab

private theorem g_nodup_of_no_split_eq {α : Type u} {β : Type v} (f : α → β) :
    ∀ (l : List α),
      (∀ l1 a l2 b l3, l = l1 ++ (a :: (l2 ++ (b :: l3))) → f a ≠ f b) →
      NoDup (l.map f)
  | [], _ => .nil
  | a :: l, hno => by
    refine .cons ?_ (g_nodup_of_no_split_eq f l (fun l1 x l2 y l3 hl =>
      hno (a :: l1) x l2 y l3 (congrArg (a :: ·) hl)))
    intro hm
    have ⟨b, hb, hfb⟩ := g_mem_map_iff.mp hm
    have ⟨l2, l3, hl⟩ := g_mem_iff_append.mp hb
    exact hno [] a l2 b l3 (congrArg (a :: ·) hl) hfb.symm

private theorem g_length_le_of_nodup_subset {α : Type u} [DecidableEq α] :
    ∀ {l1 l2 : List α}, NoDup l1 → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length
  | [], _, .nil, _ => Nat.zero_le _
  | a :: l1, l2, .cons ha hnd, hsub => by
    have ha2 : a ∈ l2 := hsub a (List.Mem.head _)
    have hsub' : ∀ x, x ∈ l1 → x ∈ delElem a l2 := fun x hx =>
      g_mem_delElem_iff.mpr ⟨hsub x (List.Mem.tail _ hx), fun hxa => ha (hxa ▸ hx)⟩
    have ih := g_length_le_of_nodup_subset hnd hsub'
    have hlt := g_length_delElem_lt_of_mem ha2
    change l1.length + 1 ≤ l2.length; omega

private theorem g_length_eq_of_nodup_equiv {α : Type u} [DecidableEq α] {l1 l2 : List α}
    (h1 : NoDup l1) (h2 : NoDup l2) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.length = l2.length := by
  have hle1 := g_length_le_of_nodup_subset h1 (fun x hx => (heq x).mp hx)
  have hle2 := g_length_le_of_nodup_subset h2 (fun x hx => (heq x).mpr hx)
  omega

private theorem g_countP_ge_one {α : Type u} {p : α → Bool} {a : α} :
    ∀ {l : List α}, a ∈ l → p a = true → 1 ≤ l.countP p
  | [], h, _ => nomatch h
  | x :: l, h, hpa => by
    rw [countP_cons_b2n]
    cases g_mem_cons_iff.mp h with
    | inl heq => subst heq; rw [hpa]; simp [b2n]
    | inr hm => have ih := g_countP_ge_one hm hpa; omega

private theorem g_countP_ge_two {α : Type u} {p : α → Bool} {a b : α} :
    ∀ {l : List α}, NoDup l → a ∈ l → b ∈ l → a ≠ b → p a = true → p b = true →
      2 ≤ l.countP p
  | [], _, h, _, _, _, _ => nomatch h
  | x :: l, .cons hx hnd, ha, hb, hab, hpa, hpb => by
    rw [countP_cons_b2n]
    cases g_mem_cons_iff.mp ha with
    | inl hax =>
      subst hax
      have hbl : b ∈ l := by
        cases g_mem_cons_iff.mp hb with
        | inl hba => exact absurd hba.symm hab
        | inr hm => exact hm
      have h1 := g_countP_ge_one hbl hpb
      rw [hpa]; simp [b2n]; omega
    | inr hal =>
      cases g_mem_cons_iff.mp hb with
      | inl hbx =>
        subst hbx
        have h1 := g_countP_ge_one hal hpa
        rw [hpb]; simp [b2n]; omega
      | inr hbl =>
        have ih := g_countP_ge_two hnd hal hbl hab hpa hpb; omega

private theorem g_countP_flip_one {α : Type u} {p q : α → Bool} {r : α} :
    ∀ {l : List α}, NoDup l → r ∈ l → p r = false → q r = true →
      (∀ x, x ∈ l → x ≠ r → p x = q x) →
      l.countP p + 1 = l.countP q
  | [], _, h, _, _, _ => nomatch h
  | a :: l, .cons ha hnd, hr, hpr, hqr, hrest => by
    rw [countP_cons_b2n, countP_cons_b2n]
    cases g_mem_cons_iff.mp hr with
    | inl hra =>
      subst hra
      have hcongr : l.countP p = l.countP q :=
        countP_congr l (fun x hx => hrest x (List.Mem.tail _ hx) (fun hxr => ha (hxr ▸ hx)))
      rw [hpr, hqr, hcongr]; unfold b2n; simp; omega
    | inr hrl =>
      have har : a ≠ r := fun heq => ha (heq.symm ▸ hrl)
      have haeq : p a = q a := hrest a (List.Mem.head _) har
      have ih := g_countP_flip_one hnd hrl hpr hqr
        (fun x hx hxr => hrest x (List.Mem.tail _ hx) hxr)
      rw [haeq]; omega

private theorem g_list_any_eq_true {α : Type u} (p : α → Bool) :
    ∀ l : List α, l.any p = true ↔ ∃ x, x ∈ l ∧ p x = true
  | [] => ⟨fun h => (by cases h), fun ⟨_, hx, _⟩ => nomatch hx⟩
  | a :: l => by
    have ih := g_list_any_eq_true p l
    cases h : p a
    · have hstep : (a :: l).any p = l.any p := by simp [h]
      rw [hstep, ih]
      constructor
      · intro ⟨x, hx, hpx⟩; exact ⟨x, List.Mem.tail _ hx, hpx⟩
      · intro ⟨x, hx, hpx⟩
        cases g_mem_cons_iff.mp hx with
        | inl heq => subst heq; rw [h] at hpx; cases hpx
        | inr hm => exact ⟨x, hm, hpx⟩
    · have hstep : (a :: l).any p = true := by simp [h]
      rw [hstep]
      exact ⟨fun _ => ⟨a, List.Mem.head _, h⟩, fun _ => rfl⟩

private theorem g_list_all_eq_true {α : Type u} (p : α → Bool) :
    ∀ l : List α, l.all p = true ↔ ∀ x, x ∈ l → p x = true
  | [] => ⟨fun _ _ hx => (nomatch hx), fun _ => rfl⟩
  | a :: l => by
    have ih := g_list_all_eq_true p l
    cases h : p a
    · have hstep : (a :: l).all p = false := by simp [h]
      rw [hstep]
      exact ⟨fun hc => (by cases hc), fun hall => (by
        have := hall a (List.Mem.head _); rw [h] at this; cases this)⟩
    · have hstep : (a :: l).all p = l.all p := by simp [h]
      rw [hstep, ih]
      constructor
      · intro hl x hx
        cases g_mem_cons_iff.mp hx with
        | inl heq => subst heq; exact h
        | inr htail => exact hl x htail
      · intro hall x hx; exact hall x (List.Mem.tail _ hx)

private theorem eq_of_foldr_le_eq {α : Type u} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) →
      l.foldr (fun i acc => f i + acc) 0 = l.foldr (fun i acc => g i + acc) 0 →
      ∀ x ∈ l, f x = g x
  | [], _, _, _, h => nomatch h
  | a :: l, hle, heq, x, hx => by
    simp only [List.foldr_cons] at heq
    have ha : f a ≤ g a := hle a (List.Mem.head _)
    have hrest_le :
        l.foldr (fun i acc => f i + acc) 0 ≤ l.foldr (fun i acc => g i + acc) 0 := by
      have rec_le : ∀ (l' : List α), (∀ y ∈ l', f y ≤ g y) →
          l'.foldr (fun i acc => f i + acc) 0 ≤ l'.foldr (fun i acc => g i + acc) 0 := by
        intro l'
        induction l' with
        | nil => intro _; exact Nat.le_refl 0
        | cons b bs ihb =>
          intro hb
          simp only [List.foldr_cons]
          have h1 := hb b (List.Mem.head _)
          have h2 := ihb (fun y hy => hb y (List.Mem.tail _ hy))
          omega
      exact rec_le l (fun y hy => hle y (List.Mem.tail _ hy))
    have ha_eq : f a = g a := by omega
    have hrest_eq : l.foldr (fun i acc => f i + acc) 0 = l.foldr (fun i acc => g i + acc) 0 := by omega
    cases g_mem_cons_iff.mp hx with
    | inl hxa => subst hxa; exact ha_eq
    | inr hxl => exact eq_of_foldr_le_eq (fun y hy => hle y (List.Mem.tail _ hy)) hrest_eq x hxl

private theorem eq_of_sumFin_eq_of_le {r : Nat} {f g : Fin r → Nat}
    (hle : ∀ c, f c ≤ g c) (heq : sumFin r f = sumFin r g) (c : Fin r) :
    f c = g c :=
  eq_of_foldr_le_eq (fun x _ => hle x) heq c (mem_finRange c)

private theorem foldr_b2n_beq {α : Type u} [BEq α] [LawfulBEq α] (a : α) :
    ∀ {l : List α}, NoDup l → a ∈ l →
      l.foldr (fun c acc => b2n (a == c) + acc) 0 = 1
  | [], _, h => nomatch h
  | x :: xs, .cons hnot hnd, hmem => by
    simp only [List.foldr_cons]
    cases hmem with
    | head =>
      have hzero : xs.foldr (fun c acc => b2n (a == c) + acc) 0 = 0 := by
        have hrec : ∀ (l' : List α), (∀ c ∈ l', (a == c) = false) →
            l'.foldr (fun c acc => b2n (a == c) + acc) 0 = 0 := by
          intro l'
          induction l' with
          | nil => intro _; rfl
          | cons b bs ih =>
            intro hb
            simp only [List.foldr_cons, hb b (List.Mem.head _), b2n, Bool.false_eq_true,
              ↓reduceIte, Nat.zero_add]
            exact ih (fun c hc => hb c (List.Mem.tail _ hc))
        apply hrec xs
        intro c hc
        cases h : (a == c)
        · rfl
        · exact absurd (beq_iff_eq.mp h ▸ hc) hnot
      rw [beq_self_eq_true, hzero]; rfl
    | tail _ hmem' =>
      have hne : (a == x) = false := by
        cases h : (a == x)
        · rfl
        · exact absurd (beq_iff_eq.mp h ▸ hmem') hnot
      rw [hne, foldr_b2n_beq a hnd hmem']; rfl

/-! ## 3. Partition Meet (`meetPart`) and Coarsening Lemmas -/

private def gFinMin {n : Nat} (a b : Fin n) : Fin n :=
  if a.val ≤ b.val then a else b

private theorem gFinMin_le_left {n : Nat} (a b : Fin n) : (gFinMin a b).val ≤ a.val := by
  unfold gFinMin; split <;> omega

private theorem gFinMin_le_right {n : Nat} (a b : Fin n) : (gFinMin a b).val ≤ b.val := by
  unfold gFinMin; split <;> omega

private def meetRepFold {n k : Nat} (P : Fin k → Fin n → Fin n) (x : Fin n) :
    Fin n → List (Fin n) → Fin n
  | acc, [] => acc
  | acc, y :: ys =>
    let same := (List.finRange k).all (fun i => P i x == P i y)
    let acc' := if same then gFinMin acc y else acc
    meetRepFold P x acc' ys

/-- Canonical common refinement (meet) of `k` partitions of `Fin n`. -/
def meetPart {n k : Nat} (P : Fin k → Fin n → Fin n) (x : Fin n) : Fin n :=
  meetRepFold P x x (List.finRange n)

private theorem meetRepFold_same {n k : Nat} (P : Fin k → Fin n → Fin n) (x : Fin n) :
    ∀ (l : List (Fin n)) (acc : Fin n),
      (∀ i : Fin k, P i x = P i acc) →
      ∀ i : Fin k, P i x = P i (meetRepFold P x acc l)
  | [], acc, hacc => hacc
  | y :: ys, acc, hacc => by
    unfold meetRepFold
    dsimp only
    apply meetRepFold_same P x ys
    cases hs : (List.finRange k).all (fun i => P i x == P i y)
    · rw [ite_eq_right (by decide)]; exact hacc
    · rw [ite_eq_left rfl]
      have hall := (g_list_all_eq_true _ _).mp hs
      unfold gFinMin
      split
      · exact hacc
      · intro i; exact beq_iff_eq.mp (hall i (mem_finRange i))

private theorem meetRepFold_le_acc {n k : Nat} (P : Fin k → Fin n → Fin n) (x : Fin n) :
    ∀ (l : List (Fin n)) (acc : Fin n), (meetRepFold P x acc l).val ≤ acc.val
  | [], _ => Nat.le_refl _
  | y :: ys, acc => by
    unfold meetRepFold
    dsimp only
    have ih := meetRepFold_le_acc P x ys
      (if (List.finRange k).all (fun i => P i x == P i y) then gFinMin acc y else acc)
    cases hs : (List.finRange k).all (fun i => P i x == P i y)
    · rw [hs] at ih; rw [ite_eq_right (by decide)] at ih ⊢; exact ih
    · rw [hs] at ih; rw [ite_eq_left rfl] at ih ⊢
      have hle := gFinMin_le_left acc y; omega

private theorem meetRepFold_le_mem {n k : Nat} (P : Fin k → Fin n → Fin n) (x : Fin n) :
    ∀ (l : List (Fin n)) (acc z : Fin n),
      z ∈ l → (∀ i : Fin k, P i x = P i z) → (meetRepFold P x acc l).val ≤ z.val
  | [], _, _, hz, _ => nomatch hz
  | y :: ys, acc, z, hz, hxz => by
    unfold meetRepFold
    dsimp only
    cases g_mem_cons_iff.mp hz with
    | inl hzy =>
      subst hzy
      have ht : (List.finRange k).all (fun i => P i x == P i z) = true :=
        (g_list_all_eq_true _ _).mpr (fun i _ => beq_iff_eq.mpr (hxz i))
      rw [ite_eq_left ht]
      have h1 := meetRepFold_le_acc P x ys (gFinMin acc z)
      have h2 := gFinMin_le_right acc z
      omega
    | inr hzys => exact meetRepFold_le_mem P x ys _ z hzys hxz

theorem meetPart_eq_iff {n k : Nat} (P : Fin k → Fin n → Fin n) (x y : Fin n) :
    meetPart P x = meetPart P y ↔ ∀ i : Fin k, P i x = P i y := by
  have hx : ∀ i : Fin k, P i x = P i (meetPart P x) :=
    meetRepFold_same P x (List.finRange n) x (fun _ => rfl)
  have hy : ∀ i : Fin k, P i y = P i (meetPart P y) :=
    meetRepFold_same P y (List.finRange n) y (fun _ => rfl)
  constructor
  · intro heq i
    have h1 := hx i
    have h2 := hy i
    rw [heq] at h1
    exact h1.trans h2.symm
  · intro hall
    have h1 : (meetPart P x).val ≤ (meetPart P y).val :=
      meetRepFold_le_mem P x (List.finRange n) x (meetPart P y) (mem_finRange _)
        (fun i => (hall i).trans (hy i))
    have h2 : (meetPart P y).val ≤ (meetPart P x).val :=
      meetRepFold_le_mem P y (List.finRange n) y (meetPart P x) (mem_finRange _)
        (fun i => (hall i).symm.trans (hx i))
    exact Fin.ext (by omega)

private theorem crossesPart_iff {n m : Nat} (inc : Fin m → Fin n → Bool)
    (p : Fin n → Fin n) (h : Fin m) :
    crossesPart inc p h = true ↔
      ∃ u v : Fin n, inc h u = true ∧ inc h v = true ∧ p u ≠ p v := by
  unfold crossesPart
  rw [g_list_any_eq_true]
  constructor
  · intro ⟨u, _, hu_and⟩
    have ⟨hu, hv_any⟩ := Bool.and_eq_true_iff.mp hu_and
    have ⟨v, _, hv_and⟩ := (g_list_any_eq_true _ _).mp hv_any
    have ⟨hv, hne⟩ := Bool.and_eq_true_iff.mp hv_and
    exact ⟨u, v, hu, hv, (g_fin_bne_iff _ _).mp hne⟩
  · intro ⟨u, v, hu, hv, hne⟩
    refine ⟨u, mem_finRange u, Bool.and_eq_true_iff.mpr ⟨hu, ?_⟩⟩
    exact (g_list_any_eq_true _ _).mpr ⟨v, mem_finRange v,
      Bool.and_eq_true_iff.mpr ⟨hv, (g_fin_bne_iff _ _).mpr hne⟩⟩

theorem crossesPart_meetPart_iff {n m k : Nat} (inc : Fin m → Fin n → Bool)
    (P : Fin k → Fin n → Fin n) (h : Fin m) :
    crossesPart inc (meetPart P) h = true ↔ ∃ i : Fin k, crossesPart inc (P i) h = true := by
  rw [crossesPart_iff]
  constructor
  · intro ⟨u, v, hu, hv, hne⟩
    have hnotall : ¬ (∀ i : Fin k, P i u = P i v) := fun hall =>
      hne ((meetPart_eq_iff P u v).mpr hall)
    cases Classical.em (∃ i : Fin k, P i u ≠ P i v) with
    | inl hex =>
      have ⟨i, hi⟩ := hex
      exact ⟨i, (crossesPart_iff inc (P i) h).mpr ⟨u, v, hu, hv, hi⟩⟩
    | inr hno =>
      exfalso; apply hnotall; intro i
      cases decEq (P i u) (P i v) with
      | isTrue heq => exact heq
      | isFalse hneq => exact absurd ⟨i, hneq⟩ hno
  · intro ⟨i, hi⟩
    have ⟨u, v, hu, hv, hne⟩ := (crossesPart_iff inc (P i) h).mp hi
    exact ⟨u, v, hu, hv, fun heq => hne ((meetPart_eq_iff P u v).mp heq i)⟩

private def imgList {n : Nat} (p : Fin n → Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun c => (List.finRange n).any (fun x => p x == c))

private theorem imgList_length {n : Nat} (p : Fin n → Fin n) :
    (imgList p).length = numParts p :=
  length_filter_eq_countP _ (List.finRange n)

private theorem noDup_imgList {n : Nat} (p : Fin n → Fin n) : NoDup (imgList p) :=
  noDup_filter _ (noDup_finRange n)

private theorem mem_imgList_iff {n : Nat} (p : Fin n → Fin n) (c : Fin n) :
    c ∈ imgList p ↔ ∃ x : Fin n, p x = c := by
  unfold imgList
  rw [List.mem_filter, g_list_any_eq_true]
  constructor
  · intro ⟨_, x, _, hpx⟩; exact ⟨x, beq_iff_eq.mp hpx⟩
  · intro ⟨x, hpx⟩; exact ⟨mem_finRange c, x, mem_finRange x, beq_iff_eq.mpr hpx⟩

private theorem numParts_le_of_coarsens {n : Nat} {p q : Fin n → Fin n}
    (href : ∀ x y, q x = q y → p x = p y) :
    numParts p ≤ numParts q := by
  let g : Fin n → Fin n := fun d =>
    if h : ∃ x : Fin n, q x = d then p (Classical.choose h) else d
  have hg : ∀ x : Fin n, g (q x) = p x := by
    intro x
    dsimp only [g]
    split
    · next hex => exact href _ _ (Classical.choose_spec hex)
    · next hno => exact absurd ⟨x, rfl⟩ hno
  have hsub : ∀ c, c ∈ imgList p → c ∈ (imgList q).map g := by
    intro c hc
    have ⟨x, hpx⟩ := (mem_imgList_iff p c).mp hc
    exact g_mem_map_iff.mpr ⟨q x, (mem_imgList_iff q (q x)).mpr ⟨x, rfl⟩, (hg x).trans hpx⟩
  have hle := g_length_le_of_nodup_subset (noDup_imgList p) hsub
  rw [imgList_length p, List.length_map, imgList_length q] at hle
  exact hle

theorem numParts_le_meetPart {n k : Nat} (P : Fin k → Fin n → Fin n) (i : Fin k) :
    numParts (P i) ≤ numParts (meetPart P) :=
  numParts_le_of_coarsens (fun x y hxy => (meetPart_eq_iff P x y).mp hxy i)

theorem coarsens_eq_of_numParts_eq {n : Nat} {p q : Fin n → Fin n}
    (href : ∀ x y, q x = q y → p x = p y)
    (heq : numParts p = numParts q) (x y : Fin n) :
    p x = p y ↔ q x = q y := by
  refine ⟨fun hpxy => ?_, href x y⟩
  cases decEq (q x) (q y) with
  | isTrue hqxy => exact hqxy
  | isFalse hqne =>
    exfalso
    let g : Fin n → Fin n := fun d =>
      if h : ∃ z : Fin n, q z = d then p (Classical.choose h) else d
    have hg : ∀ z : Fin n, g (q z) = p z := by
      intro z
      dsimp only [g]
      split
      · next hex => exact href _ _ (Classical.choose_spec hex)
      · next hno => exact absurd ⟨z, rfl⟩ hno
    let L' := delElem (q x) (imgList q)
    have hqx_mem : q x ∈ imgList q := (mem_imgList_iff q (q x)).mpr ⟨x, rfl⟩
    have hqy_mem : q y ∈ L' :=
      g_mem_delElem_iff.mpr ⟨(mem_imgList_iff q (q y)).mpr ⟨y, rfl⟩, fun h => hqne h.symm⟩
    have hsub : ∀ c, c ∈ imgList p → c ∈ L'.map g := by
      intro c hc
      have ⟨z, hpz⟩ := (mem_imgList_iff p c).mp hc
      cases decEq (q z) (q x) with
      | isTrue hqzx =>
        refine g_mem_map_iff.mpr ⟨q y, hqy_mem, ?_⟩
        rw [hg y, ← hpxy, ← hg x, ← hqzx, hg z, hpz]
      | isFalse hqzx =>
        exact g_mem_map_iff.mpr
          ⟨q z, g_mem_delElem_iff.mpr ⟨(mem_imgList_iff q (q z)).mpr ⟨z, rfl⟩, hqzx⟩,
           (hg z).trans hpz⟩
    have hle := g_length_le_of_nodup_subset (noDup_imgList p) hsub
    have hlt := g_length_delElem_lt_of_mem hqx_mem
    rw [imgList_length p, List.length_map] at hle
    rw [imgList_length q] at hlt
    dsimp only [L'] at hle
    omega

/-! ## 4. General-`r` Candidates, Bridge-Forests, `compRep`, and Chordless Swaps -/

private structure GCand (N m r : Nat) where
  h : Fin m
  color : Fin r
  u : Fin N
  v : Fin N
  deriving DecidableEq

private def gValidCand {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool)
    (X : Fin m → Bool) (c : GCand N m r) : Bool :=
  X c.h && decide (c.u.val < c.v.val) && inc c.color c.h c.u && inc c.color c.h c.v

private def gAllCands {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool)
    (X : Fin m → Bool) : List (GCand N m r) :=
  (gConcatMap (fun h =>
    gConcatMap (fun col =>
      gConcatMap (fun u =>
        (List.finRange N).map (fun v => ⟨h, col, u, v⟩))
      (List.finRange N))
    (List.finRange r))
  (List.finRange m)).filter (gValidCand inc X)

private theorem g_mem_allCands_iff {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool)
    (X : Fin m → Bool) (c : GCand N m r) :
    c ∈ gAllCands inc X ↔ gValidCand inc X c = true := by
  unfold gAllCands
  rw [List.mem_filter]
  constructor
  · intro ⟨_, hv⟩; exact hv
  · intro hv
    refine ⟨?_, hv⟩
    rw [g_mem_concatMap_iff]
    refine ⟨c.h, mem_finRange c.h, ?_⟩
    rw [g_mem_concatMap_iff]
    refine ⟨c.color, mem_finRange c.color, ?_⟩
    rw [g_mem_concatMap_iff]
    refine ⟨c.u, mem_finRange c.u, ?_⟩
    exact g_mem_map_iff.mpr ⟨c.v, mem_finRange c.v, rfl⟩

private inductive GReach {N m r : Nat} (F : List (GCand N m r)) : Fin N → Fin N → Prop where
  | refl (x : Fin N) : GReach F x x
  | step {x y z : Fin N} (e : GCand N m r) (he : e ∈ F)
      (hlink : (e.u = x ∧ e.v = y) ∨ (e.u = y ∧ e.v = x))
      (rest : GReach F y z) : GReach F x z

private theorem greach_step_u_v {N m r : Nat} {F : List (GCand N m r)} {e : GCand N m r}
    (he : e ∈ F) : GReach F e.u e.v :=
  GReach.step e he (Or.inl ⟨rfl, rfl⟩) (GReach.refl e.v)

private theorem greach_trans {N m r : Nat} {F : List (GCand N m r)} {a b c : Fin N}
    (h1 : GReach F a b) (h2 : GReach F b c) : GReach F a c := by
  induction h1 with
  | refl _ => exact h2
  | step e he hlink _ ih => exact GReach.step e he hlink (ih h2)

private theorem greach_symm {N m r : Nat} {F : List (GCand N m r)} {a b : Fin N}
    (h : GReach F a b) : GReach F b a := by
  induction h with
  | refl x => exact GReach.refl x
  | step e he hlink _ ih =>
    cases hlink with
    | inl h1 => exact greach_trans ih (GReach.step e he (Or.inr h1) (GReach.refl _))
    | inr h2 => exact greach_trans ih (GReach.step e he (Or.inl h2) (GReach.refl _))

private theorem greach_mono {N m r : Nat} {F1 F2 : List (GCand N m r)}
    (hsub : ∀ e, e ∈ F1 → e ∈ F2) {a b : Fin N} (h : GReach F1 a b) : GReach F2 a b := by
  induction h with
  | refl x => exact GReach.refl x
  | step e he hlink _ ih => exact GReach.step e (hsub e he) hlink ih

private theorem greach_replace_edge {N m r : Nat} {F1 F2 : List (GCand N m r)}
    (hrep : ∀ e, e ∈ F1 → GReach F2 e.u e.v) {a b : Fin N} (h : GReach F1 a b) :
    GReach F2 a b := by
  induction h with
  | refl x => exact GReach.refl x
  | step e he hlink _ ih =>
    have huv := hrep e he
    cases hlink with
    | inl h1 => have ⟨hu, hv⟩ := h1; subst hu; subst hv; exact greach_trans huv ih
    | inr h2 => have ⟨hu, hv⟩ := h2; subst hu; subst hv; exact greach_trans (greach_symm huv) ih

private theorem greach_nil_iff {N m r : Nat} {a b : Fin N} :
    GReach ([] : List (GCand N m r)) a b ↔ a = b := by
  constructor
  · intro h; cases h with | refl _ => rfl | step _ he _ _ => cases he
  · intro heq; subst heq; exact GReach.refl a

private theorem greach_split_or {N m r : Nat} {F : List (GCand N m r)} (y : GCand N m r)
    {a b : Fin N} (h : GReach F a b) :
    GReach (delElem y F) a b ∨ GReach (delElem y F) a y.u ∨ GReach (delElem y F) a y.v := by
  induction h with
  | refl x => exact Or.inl (GReach.refl x)
  | step e he hlink _ ih =>
    cases decEq e y with
    | isTrue hey =>
      subst hey
      cases hlink with
      | inl h1 => have ⟨hu, _⟩ := h1; subst hu; exact Or.inr (Or.inl (GReach.refl e.u))
      | inr h2 => have ⟨_, hv⟩ := h2; subst hv; exact Or.inr (Or.inr (GReach.refl e.v))
    | isFalse hey =>
      have he' : e ∈ delElem y F := g_mem_delElem_iff.mpr ⟨he, hey⟩
      cases ih with
      | inl h1 => exact Or.inl (GReach.step e he' hlink h1)
      | inr h2 =>
        cases h2 with
        | inl h2a => exact Or.inr (Or.inl (GReach.step e he' hlink h2a))
        | inr h2b => exact Or.inr (Or.inr (GReach.step e he' hlink h2b))

private theorem greach_split_edge {N m r : Nat} {F : List (GCand N m r)} (y : GCand N m r)
    {a b : Fin N} (h : GReach F a b) (hnot : ¬ GReach (delElem y F) a b) :
    (GReach (delElem y F) a y.u ∧ GReach (delElem y F) b y.v) ∨
    (GReach (delElem y F) a y.v ∧ GReach (delElem y F) b y.u) := by
  have ha : GReach (delElem y F) a y.u ∨ GReach (delElem y F) a y.v := by
    cases greach_split_or y h with | inl hab => exact absurd hab hnot | inr h2 => exact h2
  have hb : GReach (delElem y F) b y.u ∨ GReach (delElem y F) b y.v := by
    cases greach_split_or y (greach_symm h) with
    | inl hba => exact absurd (greach_symm hba) hnot | inr h2 => exact h2
  cases ha with
  | inl hau =>
    cases hb with
    | inl hbu => exact absurd (greach_trans hau (greach_symm hbu)) hnot
    | inr hbv => exact Or.inl ⟨hau, hbv⟩
  | inr hav =>
    cases hb with
    | inl hbu => exact Or.inr ⟨hav, hbu⟩
    | inr hbv => exact absurd (greach_trans hav (greach_symm hbv)) hnot

private def GForest {N m r : Nat} (F : List (GCand N m r)) : Prop :=
  NoDup F ∧ ∀ e, e ∈ F → ¬ GReach (delElem e F) e.u e.v

private theorem gforest_nil {N m r : Nat} : GForest ([] : List (GCand N m r)) :=
  ⟨.nil, fun _ h => nomatch h⟩

private theorem gforest_of_subset {N m r : Nat} {F1 F2 : List (GCand N m r)}
    (hnd : NoDup F1) (hsub : ∀ e, e ∈ F1 → e ∈ F2) (hfor : GForest F2) : GForest F1 := by
  refine ⟨hnd, fun e he hreach => hfor.2 e (hsub e he) ?_⟩
  exact greach_mono (fun f hf =>
    g_mem_delElem_iff.mpr ⟨hsub f (g_mem_delElem_iff.mp hf).1, (g_mem_delElem_iff.mp hf).2⟩) hreach

private theorem gforest_of_equiv {N m r : Nat} {F1 F2 : List (GCand N m r)}
    (hnd2 : NoDup F2) (heq : ∀ e, e ∈ F1 ↔ e ∈ F2) (hfor1 : GForest F1) : GForest F2 :=
  gforest_of_subset hnd2 (fun e he => (heq e).mpr he) hfor1

private theorem gforest_cons {N m r : Nat} {F : List (GCand N m r)} {x : GCand N m r}
    (hfor : GForest F) (hnot : ¬ GReach F x.u x.v) : GForest (x :: F) := by
  have hxnot : x ∉ F := fun hx => hnot (greach_step_u_v hx)
  refine ⟨.cons hxnot hfor.1, fun e he hreach => ?_⟩
  cases g_mem_cons_iff.mp he with
  | inl hex =>
    subst hex
    have hdel : delElem e (e :: F) = F := by
      rw [g_delElem_cons, ite_eq_left rfl, g_delElem_of_not_mem hxnot]
    rw [hdel] at hreach; exact hnot hreach
  | inr heF =>
    have hex : x ≠ e := fun h => hxnot (h.symm ▸ heF)
    have hdel_eq : delElem e (x :: F) = x :: delElem e F := by
      rw [g_delElem_cons, ite_eq_right hex]
    rw [hdel_eq] at hreach
    have hxnot' : x ∉ delElem e F := fun hx => hxnot (g_mem_delElem_iff.mp hx).1
    have hdel_x : delElem x (x :: delElem e F) = delElem e F := by
      rw [g_delElem_cons, ite_eq_left rfl, g_delElem_of_not_mem hxnot']
    have hnot_e : ¬ GReach (delElem x (x :: delElem e F)) e.u e.v := by
      rw [hdel_x]; exact hfor.2 e heF
    have hsplit := greach_split_edge x hreach hnot_e
    rw [hdel_x] at hsplit
    have hsub : ∀ f, f ∈ delElem e F → f ∈ F := fun f hf => (g_mem_delElem_iff.mp hf).1
    have heuv : GReach F e.u e.v := greach_step_u_v heF
    cases hsplit with
    | inl h1 =>
      exact hnot (greach_trans (greach_symm (greach_mono hsub h1.1))
        (greach_trans heuv (greach_mono hsub h1.2)))
    | inr h2 =>
      exact hnot (greach_trans (greach_symm (greach_mono hsub h2.2))
        (greach_trans (greach_symm heuv) (greach_mono hsub h2.1)))

private theorem greach_erase_two {N m r : Nat} {F : List (GCand N m r)}
    (hfor : GForest F) {y1 y2 : GCand N m r} (hy2 : y2 ∈ F) {u v : Fin N}
    (h1 : GReach (delElem y1 F) u v) (h2 : GReach (delElem y2 F) u v) :
    GReach (delElem y2 (delElem y1 F)) u v := by
  cases Classical.em (GReach (delElem y2 (delElem y1 F)) u v) with
  | inl hr => exact hr
  | inr hnr =>
    have hsplit := greach_split_edge y2 h1 hnr
    have hsub : ∀ f, f ∈ delElem y2 (delElem y1 F) → f ∈ delElem y2 F := fun f hf =>
      g_mem_delElem_iff.mpr ⟨(g_mem_delElem_iff.mp (g_mem_delElem_iff.mp hf).1).1,
                             (g_mem_delElem_iff.mp hf).2⟩
    cases hsplit with
    | inl hs =>
      exact absurd (greach_trans (greach_symm (greach_mono hsub hs.1))
        (greach_trans h2 (greach_mono hsub hs.2))) (hfor.2 y2 hy2)
    | inr hs =>
      exact absurd (greach_trans (greach_symm (greach_mono hsub hs.2))
        (greach_trans (greach_symm h2) (greach_mono hsub hs.1))) (hfor.2 y2 hy2)

private def gDelList {α : Type u} [DecidableEq α] : List α → List α → List α
  | [], F => F
  | d :: ds, F => gDelList ds (delElem d F)

private theorem g_mem_delList_iff {α : Type u} [DecidableEq α] :
    ∀ (D F : List α) (x : α), x ∈ gDelList D F ↔ x ∈ F ∧ x ∉ D
  | [], _, _ => ⟨fun h => ⟨h, fun hc => by cases hc⟩, fun ⟨h, _⟩ => h⟩
  | d :: ds, F, x => by
    have ih := g_mem_delList_iff ds (delElem d F) x
    change x ∈ gDelList ds (delElem d F) ↔ x ∈ F ∧ x ∉ d :: ds
    rw [ih, g_mem_delElem_iff]
    constructor
    · intro ⟨⟨hxF, hxd⟩, hxds⟩
      refine ⟨hxF, fun hm => ?_⟩
      cases g_mem_cons_iff.mp hm with | inl heq => exact hxd heq | inr htail => exact hxds htail
    · intro ⟨hxF, hnot⟩
      exact ⟨⟨hxF, fun heq => hnot (g_mem_cons_iff.mpr (Or.inl heq))⟩,
             fun hm => hnot (g_mem_cons_iff.mpr (Or.inr hm))⟩

private theorem greach_delList {N m r : Nat} {u v : Fin N} :
    ∀ (D F : List (GCand N m r)),
      GForest F → GReach F u v →
      (∀ y, y ∈ D → y ∈ F → GReach (delElem y F) u v) →
      GReach (gDelList D F) u v
  | [], _, _, hreach, _ => hreach
  | d :: ds, F, hfor, hreach, hall => by
    change GReach (gDelList ds (delElem d F)) u v
    have hfor' : GForest (delElem d F) :=
      gforest_of_subset (g_nodup_delElem hfor.1) (fun f hf => (g_mem_delElem_iff.mp hf).1) hfor
    have hreach' : GReach (delElem d F) u v := by
      cases Classical.em (d ∈ F) with
      | inl hdF => exact hall d (List.Mem.head _) hdF
      | inr hdF => rw [g_delElem_of_not_mem hdF]; exact hreach
    apply greach_delList ds (delElem d F) hfor' hreach'
    intro y hy hyF'
    have hyF : y ∈ F := (g_mem_delElem_iff.mp hyF').1
    exact greach_erase_two hfor hyF hreach' (hall y (List.Mem.tail _ hy) hyF)

private def GOnPath {N m r : Nat} (F : List (GCand N m r)) (u v : Fin N) (y : GCand N m r) : Prop :=
  GReach F u v ∧ y ∈ F ∧ ¬ GReach (delElem y F) u v

private theorem gswap_forest {N m r : Nat} {F : List (GCand N m r)} {x y : GCand N m r}
    (hfor : GForest F) (hon : GOnPath F x.u x.v y) : GForest (x :: delElem y F) :=
  gforest_cons (gforest_of_subset (g_nodup_delElem hfor.1)
    (fun _ hf => (g_mem_delElem_iff.mp hf).1) hfor) hon.2.2

private theorem gswap_reach_iff {N m r : Nat} {F : List (GCand N m r)} {x y : GCand N m r}
    (hon : GOnPath F x.u x.v y) (a b : Fin N) :
    GReach (x :: delElem y F) a b ↔ GReach F a b := by
  constructor
  · intro h
    apply greach_replace_edge _ h
    intro e he
    cases g_mem_cons_iff.mp he with
    | inl hex => subst hex; exact hon.1
    | inr he' => exact greach_step_u_v (g_mem_delElem_iff.mp he').1
  · intro h
    have hy_in_swap : GReach (x :: delElem y F) y.u y.v := by
      have hsplit := greach_split_edge y hon.1 hon.2.2
      have hsub : ∀ f, f ∈ delElem y F → f ∈ x :: delElem y F := fun f hf => List.Mem.tail _ hf
      have hxuv : GReach (x :: delElem y F) x.u x.v := greach_step_u_v (List.Mem.head _)
      cases hsplit with
      | inl hs =>
        exact greach_trans (greach_symm (greach_mono hsub hs.1))
          (greach_trans hxuv (greach_mono hsub hs.2))
      | inr hs =>
        exact greach_trans (greach_symm (greach_mono hsub hs.2))
          (greach_trans (greach_symm hxuv) (greach_mono hsub hs.1))
    apply greach_replace_edge _ h
    intro e he
    cases decEq e y with
    | isTrue hey => subst hey; exact hy_in_swap
    | isFalse hey => exact greach_step_u_v (List.Mem.tail _ (g_mem_delElem_iff.mpr ⟨he, hey⟩))

private theorem gswap_onPath_iff {N m r : Nat} {F : List (GCand N m r)} {x y : GCand N m r}
    (hfor : GForest F) (hx : x ∉ F) (hon : GOnPath F x.u x.v y)
    {u v : Fin N} (huv : GReach F u v) (hno : ¬ GOnPath F u v y)
    {y' : GCand N m r} (hy' : y' ∈ F) (hne : y' ≠ y) :
    GOnPath (x :: delElem y F) u v y' ↔ GOnPath F u v y' := by
  have hfor' : GForest (x :: delElem y F) := gswap_forest hfor hon
  have hreach_y : GReach (delElem y F) u v := by
    cases Classical.em (GReach (delElem y F) u v) with
    | inl hr => exact hr
    | inr hnr => exact absurd ⟨huv, hon.2.1, hnr⟩ hno
  have hxy' : x ≠ y' := fun heq => hx (heq.symm ▸ hy')
  have hdel_swap : delElem y' (x :: delElem y F) = x :: delElem y' (delElem y F) := by
    rw [g_delElem_cons, ite_eq_right hxy']
  have hy'_in_swap : y' ∈ x :: delElem y F :=
    List.Mem.tail _ (g_mem_delElem_iff.mpr ⟨hy', hne⟩)
  have huv' : GReach (x :: delElem y F) u v := (gswap_reach_iff hon u v).mpr huv
  constructor
  · intro hon'
    refine ⟨huv, hy', fun hry' => hon'.2.2 ?_⟩
    have hboth : GReach (delElem y' (delElem y F)) u v :=
      greach_erase_two hfor hy' hreach_y hry'
    rw [hdel_swap]
    exact greach_mono (fun f hf => List.Mem.tail _ hf) hboth
  · intro hon_old
    refine ⟨huv', hy'_in_swap, fun hry'_swap => ?_⟩
    have hnot_both : ¬ GReach (delElem y' (delElem y F)) u v := fun hboth =>
      hon_old.2.2 (greach_mono (fun f hf =>
        g_mem_delElem_iff.mpr ⟨(g_mem_delElem_iff.mp (g_mem_delElem_iff.mp hf).1).1,
                               (g_mem_delElem_iff.mp hf).2⟩) hboth)
    have hsplit := greach_split_edge y' hreach_y hnot_both
    have hsub : ∀ f, f ∈ delElem y' (delElem y F) → f ∈ delElem y' (x :: delElem y F) := by
      intro f hf; rw [hdel_swap]; exact List.Mem.tail _ hf
    cases hsplit with
    | inl hs =>
      exact hfor'.2 y' hy'_in_swap (greach_trans (greach_symm (greach_mono hsub hs.1))
        (greach_trans hry'_swap (greach_mono hsub hs.2)))
    | inr hs =>
      exact hfor'.2 y' hy'_in_swap (greach_trans (greach_symm (greach_mono hsub hs.2))
        (greach_trans (greach_symm hry'_swap) (greach_mono hsub hs.1)))

/-! ### Component Representatives `gCompRep` -/

private noncomputable def gCompRepFold {N m r : Nat} (F : List (GCand N m r)) (x : Fin N) :
    Fin N → List (Fin N) → Fin N
  | acc, [] => acc
  | acc, y :: ys =>
    let acc' := if gPropBool (GReach F x y) then gFinMin acc y else acc
    gCompRepFold F x acc' ys

private noncomputable def gCompRep {N m r : Nat} (F : List (GCand N m r)) (x : Fin N) : Fin N :=
  gCompRepFold F x x (List.finRange N)

private theorem gCompRepFold_reach {N m r : Nat} (F : List (GCand N m r)) (x : Fin N) :
    ∀ (l : List (Fin N)) (acc : Fin N),
      GReach F x acc → GReach F x (gCompRepFold F x acc l)
  | [], _, hacc => hacc
  | y :: ys, acc, hacc => by
    unfold gCompRepFold; dsimp only
    apply gCompRepFold_reach F x ys
    cases h : gPropBool (GReach F x y)
    · rw [ite_eq_right (by decide)]; exact hacc
    · rw [ite_eq_left rfl]
      have hxy := (gPropBool_eq_true _).mp h
      unfold gFinMin
      split
      · exact hacc
      · exact hxy

private theorem gCompRepFold_le_acc {N m r : Nat} (F : List (GCand N m r)) (x : Fin N) :
    ∀ (l : List (Fin N)) (acc : Fin N), (gCompRepFold F x acc l).val ≤ acc.val
  | [], _ => Nat.le_refl _
  | y :: ys, acc => by
    unfold gCompRepFold; dsimp only
    have ih := gCompRepFold_le_acc F x ys
      (if gPropBool (GReach F x y) then gFinMin acc y else acc)
    cases h : gPropBool (GReach F x y)
    · rw [h] at ih; rw [ite_eq_right (by decide)] at ih ⊢; exact ih
    · rw [h] at ih; rw [ite_eq_left rfl] at ih ⊢
      have hle := gFinMin_le_left acc y; omega

private theorem gCompRepFold_le_mem {N m r : Nat} (F : List (GCand N m r)) (x : Fin N) :
    ∀ (l : List (Fin N)) (acc z : Fin N),
      z ∈ l → GReach F x z → (gCompRepFold F x acc l).val ≤ z.val
  | [], _, _, hz, _ => nomatch hz
  | y :: ys, acc, z, hz, hxz => by
    unfold gCompRepFold; dsimp only
    cases g_mem_cons_iff.mp hz with
    | inl hzy =>
      subst hzy
      have ht := (gPropBool_eq_true _).mpr hxz
      rw [ite_eq_left ht]
      have h1 := gCompRepFold_le_acc F x ys (gFinMin acc z)
      have h2 := gFinMin_le_right acc z; omega
    | inr hzys => exact gCompRepFold_le_mem F x ys _ z hzys hxz

private theorem gCompRep_reach {N m r : Nat} (F : List (GCand N m r)) (x : Fin N) :
    GReach F x (gCompRep F x) :=
  gCompRepFold_reach F x (List.finRange N) x (GReach.refl x)

private theorem gCompRep_le {N m r : Nat} (F : List (GCand N m r)) (x y : Fin N)
    (h : GReach F x y) : (gCompRep F x).val ≤ y.val :=
  gCompRepFold_le_mem F x (List.finRange N) x y (mem_finRange y) h

private theorem gCompRep_le_self {N m r : Nat} (F : List (GCand N m r)) (x : Fin N) :
    (gCompRep F x).val ≤ x.val :=
  gCompRep_le F x x (GReach.refl x)

private theorem gCompRep_eq_iff {N m r : Nat} (F : List (GCand N m r)) (x y : Fin N) :
    gCompRep F x = gCompRep F y ↔ GReach F x y := by
  constructor
  · intro heq
    have hx := gCompRep_reach F x
    have hy := gCompRep_reach F y
    rw [heq] at hx
    exact greach_trans hx (greach_symm hy)
  · intro hxy
    have h1 := gCompRep_le F x (gCompRep F y) (greach_trans hxy (gCompRep_reach F y))
    have h2 := gCompRep_le F y (gCompRep F x) (greach_trans (greach_symm hxy) (gCompRep_reach F x))
    exact Fin.ext (by omega)

private theorem gCompRep_idemp {N m r : Nat} (F : List (GCand N m r)) (x : Fin N) :
    gCompRep F (gCompRep F x) = gCompRep F x :=
  (gCompRep_eq_iff F (gCompRep F x) x).mpr (greach_symm (gCompRep_reach F x))

private theorem greach_isolated {N m r : Nat} {F : List (GCand N m r)} {v w : Fin N}
    (hiso : ∀ e ∈ F, e.u ≠ v ∧ e.v ≠ v) (h : GReach F v w) : w = v := by
  cases h with
  | refl => rfl
  | step e he hlink _ =>
    exfalso
    have ⟨hu, hv⟩ := hiso e he
    cases hlink with
    | inl h1 => exact hu h1.1
    | inr h2 => exact hv h2.2

private theorem gCompRep_isolated {N m r : Nat} (F : List (GCand N m r)) (v : Fin N)
    (hiso : ∀ e ∈ F, e.u ≠ v ∧ e.v ≠ v) : gCompRep F v = v :=
  greach_isolated hiso (gCompRep_reach F v)

private theorem g_numParts_compRep_eq_countRoots {N m r : Nat} (F : List (GCand N m r)) :
    numParts (gCompRep F) = (List.finRange N).countP (fun c => gCompRep F c == c) := by
  unfold numParts
  apply countP_congr
  intro c _
  cases h : (gCompRep F c == c)
  · cases h2 : (List.finRange N).any (fun x => gCompRep F x == c)
    · rfl
    · have ⟨x, _, hxc⟩ := (g_list_any_eq_true _ _).mp h2
      have hxeq := beq_iff_eq.mp hxc
      have hcc : gCompRep F c = c := by rw [← hxeq]; exact gCompRep_idemp F x
      have ht := beq_iff_eq.mpr hcc
      rw [ht] at h; cases h
  · have hcc := beq_iff_eq.mp h
    exact (g_list_any_eq_true _ _).mpr ⟨c, mem_finRange c, beq_iff_eq.mpr hcc⟩

private theorem g_numParts_compRep_nil {N m r : Nat} :
    numParts (gCompRep ([] : List (GCand N m r))) = N := by
  rw [g_numParts_compRep_eq_countRoots]
  have hcongr :
      (List.finRange N).countP (fun c => gCompRep ([] : List (GCand N m r)) c == c) =
      (List.finRange N).countP (fun _ => true) := by
    apply countP_congr
    intro c _
    have hc : gCompRep ([] : List (GCand N m r)) c = c :=
      (greach_nil_iff.mp (gCompRep_reach [] c)).symm
    exact beq_iff_eq.mpr hc
  rw [hcongr, countP_eq_length_of_true _ (fun _ => rfl), length_finRange]

private theorem g_numParts_compRep_cons {N m r : Nat} {F : List (GCand N m r)} {e : GCand N m r}
    (hne : ¬ GReach F e.u e.v) :
    numParts (gCompRep (e :: F)) + 1 = numParts (gCompRep F) := by
  rw [g_numParts_compRep_eq_countRoots, g_numParts_compRep_eq_countRoots]
  let r1 : Fin N := gCompRep F e.u
  let r2 : Fin N := gCompRep F e.v
  have hr12 : r1 ≠ r2 := fun heq => hne ((gCompRep_eq_iff F e.u e.v).mp heq)
  have hr12_val : r1.val ≠ r2.val := fun h => hr12 (Fin.ext h)
  let rmax : Fin N := if r1.val < r2.val then r2 else r1
  let rmin : Fin N := if r1.val < r2.val then r1 else r2
  have hmin_lt_max : rmin.val < rmax.val := by
    dsimp [rmin, rmax]
    cases Nat.lt_or_ge r1.val r2.val with
    | inl hlt => rw [ite_eq_left hlt, ite_eq_left hlt]; exact hlt
    | inr hge =>
      have hnot : ¬ (r1.val < r2.val) := by omega
      rw [ite_eq_right hnot, ite_eq_right hnot]; omega
  have hrmax_root : gCompRep F rmax = rmax := by
    dsimp [rmax, r1, r2]; split
    · exact gCompRep_idemp F e.v
    · exact gCompRep_idemp F e.u
  have he_ef : GReach (e :: F) e.u e.v := greach_step_u_v (List.Mem.head _)
  have hsub : ∀ f, f ∈ F → f ∈ e :: F := fun f hf => List.Mem.tail _ hf
  have hr12_ef : GReach (e :: F) r1 r2 :=
    greach_trans (greach_symm (greach_mono hsub (gCompRep_reach F e.u)))
      (greach_trans he_ef (greach_mono hsub (gCompRep_reach F e.v)))
  have hrmax_to_rmin : GReach (e :: F) rmax rmin := by
    dsimp [rmax, rmin]
    cases Nat.lt_or_ge r1.val r2.val with
    | inl hlt => rw [ite_eq_left hlt, ite_eq_left hlt]; exact greach_symm hr12_ef
    | inr hge =>
      have hnot : ¬ (r1.val < r2.val) := by omega
      rw [ite_eq_right hnot, ite_eq_right hnot]; exact hr12_ef
  have hrmax_false : (gCompRep (e :: F) rmax == rmax) = false := by
    cases h : (gCompRep (e :: F) rmax == rmax)
    · rfl
    · have heq := beq_iff_eq.mp h
      have hle := gCompRep_le (e :: F) rmax rmin hrmax_to_rmin
      rw [heq] at hle; omega
  have hrmax_true : (gCompRep F rmax == rmax) = true := beq_iff_eq.mpr hrmax_root
  have henotF : e ∉ F := fun hm => hne (greach_step_u_v hm)
  have hdel_e : delElem e (e :: F) = F := by
    rw [g_delElem_cons, ite_eq_left rfl, g_delElem_of_not_mem henotF]
  apply g_countP_flip_one
    (p := fun c => gCompRep (e :: F) c == c) (q := fun c => gCompRep F c == c)
    (noDup_finRange N) (mem_finRange rmax) hrmax_false hrmax_true
  intro c _ hcrmax
  cases hF : (gCompRep F c == c)
  · have hFne : gCompRep F c ≠ c := fun heq => by
      have ht := beq_iff_eq.mpr heq; rw [ht] at hF; cases hF
    have hFle := gCompRep_le_self F c
    have hFne_val : (gCompRep F c).val ≠ c.val := fun h => hFne (Fin.ext h)
    have hEFle := gCompRep_le (e :: F) c (gCompRep F c) (greach_mono hsub (gCompRep_reach F c))
    cases hEF : (gCompRep (e :: F) c == c)
    · rfl
    · have heq := beq_iff_eq.mp hEF; rw [heq] at hEFle; omega
  · have hFeq := beq_iff_eq.mp hF
    cases hEF : (gCompRep (e :: F) c == c)
    · exfalso
      have hEFne : gCompRep (e :: F) c ≠ c := fun heq => by
        have ht := beq_iff_eq.mpr heq; rw [ht] at hEF; cases hEF
      have hEFle := gCompRep_le_self (e :: F) c
      have hEFne_val : (gCompRep (e :: F) c).val ≠ c.val := fun h => hEFne (Fin.ext h)
      let z := gCompRep (e :: F) c
      have hz_lt : z.val < c.val := by omega
      have hcz_ef := gCompRep_reach (e :: F) c
      have hcz_notF : ¬ GReach (delElem e (e :: F)) c z := by
        rw [hdel_e]; intro hczF
        have hle := gCompRep_le F c z hczF; rw [hFeq] at hle; omega
      have hsplit := greach_split_edge e hcz_ef hcz_notF
      rw [hdel_e] at hsplit
      cases hsplit with
      | inl hs =>
        have hcr1 : c = r1 := by rw [← hFeq]; exact (gCompRep_eq_iff F c e.u).mpr hs.1
        have hr1_lt_r2 : r1.val < r2.val := by
          cases Nat.lt_or_ge r1.val r2.val with
          | inl hlt => exact hlt
          | inr hge =>
            have hnotlt : ¬ (r1.val < r2.val) := by omega
            have hrmax_eq : rmax = r1 := by dsimp [rmax]; rw [ite_eq_right hnotlt]
            exact absurd (hcr1.trans hrmax_eq.symm) hcrmax
        have hr2_le_z := gCompRep_le F e.v z (greach_symm hs.2)
        rw [hcr1] at hz_lt; omega
      | inr hs =>
        have hcr2 : c = r2 := by rw [← hFeq]; exact (gCompRep_eq_iff F c e.v).mpr hs.1
        have hr2_lt_r1 : r2.val < r1.val := by
          cases Nat.lt_or_ge r1.val r2.val with
          | inl hlt =>
            have hrmax_eq : rmax = r2 := by dsimp [rmax]; rw [ite_eq_left hlt]
            exact absurd (hcr2.trans hrmax_eq.symm) hcrmax
          | inr hge => omega
        have hr1_le_z := gCompRep_le F e.u z (greach_symm hs.2)
        rw [hcr2] at hz_lt; omega
    · rfl

private theorem g_forest_numParts_add_length {N m r : Nat} :
    ∀ (F : List (GCand N m r)), GForest F → numParts (gCompRep F) + F.length = N
  | [], _ => by
    change numParts (gCompRep []) + 0 = N
    rw [g_numParts_compRep_nil]; omega
  | e :: F, hfor => by
    have henot : e ∉ F := by cases hfor.1 with | cons ha _ => exact ha
    have hndF : NoDup F := by cases hfor.1 with | cons _ hnd => exact hnd
    have hdel : delElem e (e :: F) = F := by
      rw [g_delElem_cons, ite_eq_left rfl, g_delElem_of_not_mem henot]
    have hne : ¬ GReach F e.u e.v := by
      have h := hfor.2 e (List.Mem.head _); rw [hdel] at h; exact h
    have hforF := gforest_of_subset hndF (fun f hf => List.Mem.tail _ hf) hfor
    have ih := g_forest_numParts_add_length F hforF
    have hstep := g_numParts_compRep_cons hne
    change numParts (gCompRep (e :: F)) + (F.length + 1) = N
    omega

private theorem g_numParts_le_compRep {N m r : Nat} (F : List (GCand N m r)) (p : Fin N → Fin N)
    (hstay : ∀ e ∈ F, p e.u = p e.v) : numParts p ≤ numParts (gCompRep F) := by
  apply numParts_le_of_coarsens
  intro x y hxy
  have hreach : GReach F x y := (gCompRep_eq_iff F x y).mp hxy
  clear hxy
  induction hreach with
  | refl _ => rfl
  | step e he hlink _ ih =>
    have huv := hstay e he
    cases hlink with
    | inl h1 => have ⟨hu, hv⟩ := h1; subst hu; subst hv; exact huv.trans ih
    | inr h2 => have ⟨hu, hv⟩ := h2; subst hu; subst hv; exact huv.symm.trans ih

/-! ### Chordless Reverse-Order Swap Induction -/

private inductive GChordless {N m r : Nat} (F : List (GCand N m r)) :
    List (GCand N m r × GCand N m r) → Prop where
  | nil : GChordless F []
  | cons {p : GCand N m r × GCand N m r} {rest : List (GCand N m r × GCand N m r)}
      (hx : p.1 ∉ F) (hy : p.2 ∈ F) (hon : GOnPath F p.1.u p.1.v p.2)
      (hx_disj : ∀ q, q ∈ rest → q.1 ≠ p.1)
      (hy_disj : ∀ q, q ∈ rest → q.2 ≠ p.2)
      (hno_chord : ∀ q, q ∈ rest → ¬ GOnPath F q.1.u q.1.v p.2)
      (hrest : GChordless F rest) :
      GChordless F (p :: rest)

private theorem gchordless_mem {N m r : Nat} {F : List (GCand N m r)}
    {qs : List (GCand N m r × GCand N m r)} (hc : GChordless F qs) :
    ∀ q, q ∈ qs → q.1 ∉ F ∧ q.2 ∈ F ∧ GOnPath F q.1.u q.1.v q.2 := by
  induction hc with
  | nil => intro _ hq; cases hq
  | cons hx hy hon _ _ _ _ ih =>
    intro q hq
    cases g_mem_cons_iff.mp hq with
    | inl heq => subst heq; exact ⟨hx, hy, hon⟩
    | inr htail => exact ih q htail

private def gApplySwaps {N m r : Nat} :
    List (GCand N m r) → List (GCand N m r × GCand N m r) → List (GCand N m r)
  | F, [] => F
  | F, p :: rest => gApplySwaps (p.1 :: delElem p.2 F) rest

private theorem gchordless_after_one_swap {N m r : Nat} {F : List (GCand N m r)}
    (hfor : GForest F) {x y : GCand N m r} (hx : x ∉ F) (hon : GOnPath F x.u x.v y) :
    ∀ {rest : List (GCand N m r × GCand N m r)},
      GChordless F rest →
      (∀ q, q ∈ rest → q.1 ≠ x) →
      (∀ q, q ∈ rest → q.2 ≠ y) →
      (∀ q, q ∈ rest → ¬ GOnPath F q.1.u q.1.v y) →
      GChordless (x :: delElem y F) rest
  | [], .nil, _, _, _ => .nil
  | p :: rest', .cons hpx hpy hpon hxd hyd hnc hrest', hqx, hqy, hqnc => by
    have hp1x := hqx p (List.Mem.head _)
    have hp2y := hqy p (List.Mem.head _)
    have hpnc := hqnc p (List.Mem.head _)
    refine .cons ?_ ?_ ?_ hxd hyd ?_ ?_
    · intro hm
      cases g_mem_cons_iff.mp hm with
      | inl heq => exact hp1x heq
      | inr htail => exact hpx (g_mem_delElem_iff.mp htail).1
    · exact List.Mem.tail _ (g_mem_delElem_iff.mpr ⟨hpy, hp2y⟩)
    · exact (gswap_onPath_iff hfor hx hon hpon.1 hpnc hpy hp2y).mpr hpon
    · intro q hq hqon'
      have hqmem := gchordless_mem hrest' q hq
      have hqnc_y := hqnc q (List.Mem.tail _ hq)
      exact hnc q hq ((gswap_onPath_iff hfor hx hon hqmem.2.2.1 hqnc_y hpy hp2y).mp hqon')
    · exact gchordless_after_one_swap hfor hx hon hrest'
        (fun q hq => hqx q (List.Mem.tail _ hq))
        (fun q hq => hqy q (List.Mem.tail _ hq))
        (fun q hq => hqnc q (List.Mem.tail _ hq))

private theorem gchordless_swaps_forest {N m r : Nat} :
    ∀ {qs : List (GCand N m r × GCand N m r)} {F : List (GCand N m r)},
      GForest F → GChordless F qs →
      GForest (gApplySwaps F qs) ∧
      (∀ a b : Fin N, GReach (gApplySwaps F qs) a b ↔ GReach F a b) ∧
      (∀ e, e ∈ gApplySwaps F qs ↔ e ∈ qs.map Prod.fst ∨ (e ∈ F ∧ e ∉ qs.map Prod.snd))
  | [], F, hfor, .nil =>
    ⟨hfor, fun _ _ => ⟨fun h => h, fun h => h⟩,
     fun e => ⟨fun h => Or.inr ⟨h, fun hc => by cases hc⟩, fun h => by
       cases h with | inl h1 => cases h1 | inr h2 => exact h2.1⟩⟩
  | p :: rest, F, hfor, .cons hx hy hon hxd hyd hnc hrest => by
    let F' := p.1 :: delElem p.2 F
    have hfor' := gswap_forest hfor hon
    have hchord' := gchordless_after_one_swap hfor hx hon hrest hxd hyd hnc
    have ⟨ih_for, ih_reach, ih_mem⟩ := gchordless_swaps_forest hfor' hchord'
    refine ⟨ih_for, ?_, ?_⟩
    · intro a b
      exact ⟨fun h => (gswap_reach_iff hon a b).mp ((ih_reach a b).mp h),
             fun h => (ih_reach a b).mpr ((gswap_reach_iff hon a b).mpr h)⟩
    · intro e
      change e ∈ gApplySwaps F' rest ↔
        e ∈ p.1 :: rest.map Prod.fst ∨ (e ∈ F ∧ e ∉ p.2 :: rest.map Prod.snd)
      rw [ih_mem e]
      have hp1_not_snd : p.1 ∉ rest.map Prod.snd := by
        intro hm
        have ⟨q, hq, hqp⟩ := g_mem_map_iff.mp hm
        exact hx (hqp ▸ (gchordless_mem hrest q hq).2.1)
      constructor
      · intro h
        cases h with
        | inl h1 => exact Or.inl (List.Mem.tail _ h1)
        | inr h2 =>
          have ⟨heF', henot⟩ := h2
          cases g_mem_cons_iff.mp heF' with
          | inl heq => exact Or.inl (g_mem_cons_iff.mpr (Or.inl heq))
          | inr hdel =>
            have ⟨heF, hene⟩ := g_mem_delElem_iff.mp hdel
            refine Or.inr ⟨heF, fun hm => ?_⟩
            cases g_mem_cons_iff.mp hm with
            | inl h2a => exact hene h2a
            | inr h2b => exact henot h2b
      · intro h
        cases h with
        | inl h1 =>
          cases g_mem_cons_iff.mp h1 with
          | inl heq => subst heq; exact Or.inr ⟨List.Mem.head _, hp1_not_snd⟩
          | inr htail => exact Or.inl htail
        | inr h2 =>
          have ⟨heF, henot⟩ := h2
          have hene : e ≠ p.2 := fun h2a => henot (g_mem_cons_iff.mpr (Or.inl h2a))
          have henot' : e ∉ rest.map Prod.snd := fun h2b => henot (g_mem_cons_iff.mpr (Or.inr h2b))
          exact Or.inr ⟨List.Mem.tail _ (g_mem_delElem_iff.mpr ⟨heF, hene⟩), henot'⟩

private theorem gchordless_of_rev_split {N m r : Nat} (F : List (GCand N m r)) :
    ∀ (qs : List (GCand N m r × GCand N m r)),
      (∀ q, q ∈ qs → q.1 ∉ F ∧ q.2 ∈ F ∧ GOnPath F q.1.u q.1.v q.2) →
      NoDup (qs.map Prod.fst) →
      NoDup (qs.map Prod.snd) →
      (∀ l1 p2 l2 p1 l3, qs = l1 ++ (p2 :: (l2 ++ (p1 :: l3))) → ¬ GOnPath F p1.1.u p1.1.v p2.2) →
      GChordless F qs
  | [], _, _, _, _ => .nil
  | p :: rest, hall, .cons hfst hnd1, .cons hsnd hnd2, hsplit => by
    have hp := hall p (List.Mem.head _)
    refine .cons hp.1 hp.2.1 hp.2.2 ?_ ?_ ?_ ?_
    · intro q hq hqp; exact hfst (g_mem_map_iff.mpr ⟨q, hq, hqp⟩)
    · intro q hq hqp; exact hsnd (g_mem_map_iff.mpr ⟨q, hq, hqp⟩)
    · intro q hq
      have ⟨l2, l3, hrest⟩ := g_mem_iff_append.mp hq
      exact hsplit [] p l2 q l3 (congrArg (p :: ·) hrest)
    · exact gchordless_of_rev_split F rest
        (fun q hq => hall q (List.Mem.tail _ hq)) hnd1 hnd2
        (fun l1 p2 l2 p1 l3 h => hsplit (p :: l1) p2 l2 p1 l3 (congrArg (p :: ·) h))

/-! ## 5. General-`r` Augmenting-Path Engine (`augment_step`, `no_augment_dual`, `commonIndep_le_dual`) -/

private def gColorFilter {N m r : Nat} (I : List (GCand N m r)) (c : Fin r) :
    List (GCand N m r) :=
  I.filter (fun e => e.color == c)

private theorem g_mem_colorFilter_iff {N m r : Nat} {I : List (GCand N m r)} {c : Fin r}
    {e : GCand N m r} :
    e ∈ gColorFilter I c ↔ e ∈ I ∧ e.color = c := by
  unfold gColorFilter
  rw [List.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, beq_iff_eq.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, beq_iff_eq.mpr h2⟩⟩

private theorem g_sumFin_length_colorFilter {N m r : Nat} :
    ∀ (I : List (GCand N m r)), sumFin r (fun c => (gColorFilter I c).length) = I.length
  | [] => sumFin_zero r
  | a :: l => by
    have ih := g_sumFin_length_colorFilter l
    have hstep : sumFin r (fun c => (gColorFilter (a :: l) c).length) =
        sumFin r (fun c => b2n (a.color == c) + (gColorFilter l c).length) := by
      apply sumFin_congr
      intro c
      unfold gColorFilter
      rw [length_filter_eq_countP, length_filter_eq_countP, countP_cons_b2n]
    rw [hstep, sumFin_add, ih]
    have h1 : sumFin r (fun c => b2n (a.color == c)) = 1 :=
      foldr_b2n_beq a.color (noDup_finRange r) (mem_finRange a.color)
    rw [h1, List.length_cons]; omega

private theorem g_sumFin_countP_colorFilter {N m r : Nat} (p : GCand N m r → Bool) :
    ∀ (I : List (GCand N m r)),
      sumFin r (fun c => ((gColorFilter I c).filter p).length) = I.countP p
  | [] => sumFin_zero r
  | a :: l => by
    have ih := g_sumFin_countP_colorFilter p l
    rw [countP_cons_b2n]
    have hstep : sumFin r (fun c => ((gColorFilter (a :: l) c).filter p).length) =
        sumFin r (fun c => (if p a then b2n (a.color == c) else 0) +
                           ((gColorFilter l c).filter p).length) := by
      apply sumFin_congr
      intro c
      unfold gColorFilter
      cases hc : (a.color == c) <;> cases hp : p a <;> simp [hc, hp, b2n] <;> omega
    rw [hstep, sumFin_add, ih]
    cases hp : p a
    · simp [b2n, sumFin_zero]
    · simp only [↓reduceIte]
      have h1 : sumFin r (fun c => b2n (a.color == c)) = 1 :=
        foldr_b2n_beq a.color (noDup_finRange r) (mem_finRange a.color)
      rw [h1]; rfl

private def GCommonIndep {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool)
    (X : Fin m → Bool) (I : List (GCand N m r)) : Prop :=
  (∀ e, e ∈ I → e ∈ gAllCands inc X) ∧
  NoDup (I.map (·.h)) ∧
  ∀ c : Fin r, GForest (gColorFilter I c)

private theorem gCommonIndep_nil {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool)
    (X : Fin m → Bool) : GCommonIndep inc X [] :=
  ⟨fun _ h => (nomatch h), NoDup.nil, fun _ => gforest_nil⟩

private theorem gCommonIndep_length_le {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool)
    (X : Fin m → Bool) (I : List (GCand N m r)) (hI : GCommonIndep inc X I) :
    I.length ≤ m := by
  have hle := g_length_le_of_nodup_subset hI.2.1 (fun h _ => mem_finRange h)
  rw [List.length_map, length_finRange] at hle
  exact hle

private def GX1 {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool) (X : Fin m → Bool)
    (I : List (GCand N m r)) (x : GCand N m r) : Prop :=
  x ∈ gAllCands inc X ∧ x ∉ I ∧ ∀ y, y ∈ I → y.h ≠ x.h

private def GX2 {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool) (X : Fin m → Bool)
    (I : List (GCand N m r)) (x : GCand N m r) : Prop :=
  x ∈ gAllCands inc X ∧ x ∉ I ∧ ¬ GReach (gColorFilter I x.color) x.u x.v

private def GEdgeR {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool) (X : Fin m → Bool)
    (I : List (GCand N m r)) (x y : GCand N m r) : Prop :=
  x ∈ gAllCands inc X ∧ x ∉ I ∧ y ∈ I ∧ x.color = y.color ∧
  GOnPath (gColorFilter I x.color) x.u x.v y

private def GEdgeL {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool) (X : Fin m → Bool)
    (I : List (GCand N m r)) (y x : GCand N m r) : Prop :=
  y ∈ I ∧ x ∈ gAllCands inc X ∧ x ∉ I ∧ y.h = x.h

private inductive GValidChain {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool) (X : Fin m → Bool)
    (I : List (GCand N m r)) :
    GCand N m r → List (GCand N m r × GCand N m r) → GCand N m r → Prop where
  | nil {x z : GCand N m r} (hxz : x = z) (hin : x ∈ gAllCands inc X) (hout : x ∉ I) :
      GValidChain inc X I x [] z
  | cons {x x' z : GCand N m r} {p : GCand N m r × GCand N m r}
      {rest : List (GCand N m r × GCand N m r)}
      (hxeq : p.1 = x) (hR : GEdgeR inc X I p.1 p.2) (hL : GEdgeL inc X I p.2 x')
      (hrest : GValidChain inc X I x' rest z) :
      GValidChain inc X I x (p :: rest) z

private theorem gValidChain_start_out {N m r : Nat} {inc : Fin r → Fin m → Fin N → Bool}
    {X : Fin m → Bool} {I : List (GCand N m r)} {x0 xe : GCand N m r}
    {ps : List (GCand N m r × GCand N m r)} (hc : GValidChain inc X I x0 ps xe) :
    x0 ∈ gAllCands inc X ∧ x0 ∉ I := by
  cases hc with
  | nil _ hin hout => exact ⟨hin, hout⟩
  | cons hxeq hR _ _ => rw [← hxeq]; exact ⟨hR.1, hR.2.1⟩

private theorem gValidChain_end_out {N m r : Nat} {inc : Fin r → Fin m → Fin N → Bool}
    {X : Fin m → Bool} {I : List (GCand N m r)} {x0 xe : GCand N m r}
    {ps : List (GCand N m r × GCand N m r)} (hc : GValidChain inc X I x0 ps xe) :
    xe ∈ gAllCands inc X ∧ xe ∉ I := by
  induction hc with
  | nil hxz hin hout => subst hxz; exact ⟨hin, hout⟩
  | cons _ _ _ _ ih => exact ih

private theorem gValidChain_mem_edgeR {N m r : Nat} {inc : Fin r → Fin m → Fin N → Bool}
    {X : Fin m → Bool} {I : List (GCand N m r)} {x0 xe : GCand N m r}
    {ps : List (GCand N m r × GCand N m r)} (hc : GValidChain inc X I x0 ps xe) :
    ∀ p, p ∈ ps → GEdgeR inc X I p.1 p.2 := by
  induction hc with
  | nil _ _ _ => intro _ h; cases h
  | cons _ hR _ _ ih =>
    intro q hq
    cases g_mem_cons_iff.mp hq with
    | inl heq => subst heq; exact hR
    | inr htail => exact ih q htail

private theorem gValidChain_append {N m r : Nat} {inc : Fin r → Fin m → Fin N → Bool}
    {X : Fin m → Bool} {I : List (GCand N m r)} {x0 xm xe : GCand N m r}
    {l1 l2 : List (GCand N m r × GCand N m r)}
    (h1 : GValidChain inc X I x0 l1 xm) (h2 : GValidChain inc X I xm l2 xe) :
    GValidChain inc X I x0 (l1 ++ l2) xe := by
  induction h1 with
  | nil hxz _ _ => subst hxz; exact h2
  | cons hxeq hR hL _ ih => exact GValidChain.cons hxeq hR hL (ih h2)

private theorem gValidChain_split {N m r : Nat} {inc : Fin r → Fin m → Fin N → Bool}
    {X : Fin m → Bool} {I : List (GCand N m r)} :
    ∀ (l1 l2 : List (GCand N m r × GCand N m r)) (x0 xe : GCand N m r),
      GValidChain inc X I x0 (l1 ++ l2) xe →
      ∃ xm, GValidChain inc X I x0 l1 xm ∧ GValidChain inc X I xm l2 xe
  | [], _, x0, _, h =>
    let ⟨hin, hout⟩ := gValidChain_start_out h
    ⟨x0, GValidChain.nil rfl hin hout, h⟩
  | _ :: l1, l2, x0, xe, h => by
    cases h with
    | cons hxeq hR hL hrest =>
      have ⟨xm, h1, h2⟩ := gValidChain_split l1 l2 _ xe hrest
      exact ⟨xm, GValidChain.cons hxeq hR hL h1, h2⟩

private theorem gValidChain_xs_map_h {N m r : Nat} {inc : Fin r → Fin m → Fin N → Bool}
    {X : Fin m → Bool} {I : List (GCand N m r)} {x0 xe : GCand N m r}
    {ps : List (GCand N m r × GCand N m r)} (hc : GValidChain inc X I x0 ps xe) :
    (ps.map Prod.fst ++ [xe]).map (·.h) = x0.h :: (ps.map Prod.snd).map (·.h) := by
  induction hc with
  | nil hxz _ _ => subst hxz; rfl
  | cons hxeq _ hL _ ih =>
    simp only [List.map_cons, List.cons_append, hxeq, hL.2.2.2]
    exact congrArg (_ :: ·) ih

/-- Core constructive augmentation step: produces `I'` extending `I` by the single new hyperedge
`e0 = x0.h ∈ X \ I.map (·.h)`. Proves BOTH optimality of max `I` AND the matroid exchange axiom! -/
private theorem augment_step {N m r : Nat} {inc : Fin r → Fin m → Fin N → Bool}
    {X : Fin m → Bool} {I : List (GCand N m r)}
    (hI : GCommonIndep inc X I)
    (hex : ∃ x0 ps xe, GX1 inc X I x0 ∧ GX2 inc X I xe ∧ GValidChain inc X I x0 ps xe) :
    ∃ (e0 : Fin m) (I' : List (GCand N m r)),
      X e0 = true ∧
      e0 ∉ I.map (·.h) ∧
      GCommonIndep inc X I' ∧
      I'.length = I.length + 1 ∧
      (∀ h, h ∈ I'.map (·.h) ↔ h = e0 ∨ h ∈ I.map (·.h)) := by
  have ⟨kmin, ⟨x0, ps, xe, hlen, hX1, hX2, hchain⟩, hmin⟩ :=
    g_exists_min_nat
      (fun k => ∃ x0 ps xe, ps.length = k ∧ GX1 inc X I x0 ∧ GX2 inc X I xe ∧
        GValidChain inc X I x0 ps xe)
      (by have ⟨x0, ps, xe, h1, h2, h3⟩ := hex; exact ⟨ps.length, x0, ps, xe, rfl, h1, h2, h3⟩)
  have hno_shortcut :
      ∀ l1 p1 l2 p2 l3, ps = l1 ++ (p1 :: (l2 ++ (p2 :: l3))) → ¬ GEdgeR inc X I p1.1 p2.2 := by
    intro l1 p1 l2 p2 l3 hps hEdge
    have hc12 : GValidChain inc X I x0 (l1 ++ (p1 :: (l2 ++ (p2 :: l3)))) xe := by
      rw [← hps]; exact hchain
    have ⟨xm1, hc_pref, hc_tail1⟩ := gValidChain_split l1 (p1 :: (l2 ++ (p2 :: l3))) x0 xe hc12
    have hxm1 : p1.1 = xm1 := by cases hc_tail1 with | cons hxeq _ _ _ => exact hxeq
    have hc23 : GValidChain inc X I x0 ((l1 ++ p1 :: l2) ++ (p2 :: l3)) xe := by
      rw [List.append_assoc, List.cons_append]; exact hc12
    have ⟨_, _, hc_tail2⟩ := gValidChain_split (l1 ++ p1 :: l2) (p2 :: l3) x0 xe hc23
    cases hc_tail2 with
    | cons _ _ hL2 hc_suff =>
      have hshort : GValidChain inc X I x0 (l1 ++ (p1.1, p2.2) :: l3) xe :=
        gValidChain_append hc_pref (GValidChain.cons hxm1 hEdge hL2 hc_suff)
      have hlen_lt : (l1 ++ (p1.1, p2.2) :: l3).length < kmin := by
        rw [← hlen, hps]; simp only [List.length_append, List.length_cons]; omega
      exact hmin _ hlen_lt ⟨x0, l1 ++ (p1.1, p2.2) :: l3, xe, rfl, hX1, hX2, hshort⟩
  let xs : List (GCand N m r) := ps.map Prod.fst ++ [xe]
  let ys : List (GCand N m r) := ps.map Prod.snd
  have hnd_ys : NoDup ys := by
    apply g_nodup_of_no_split_eq Prod.snd ps
    intro l1 p1 l2 p2 l3 hps heq
    have hp1R := gValidChain_mem_edgeR hchain p1
      (hps.symm ▸ g_mem_append_iff.mpr (Or.inr (List.Mem.head _)))
    rw [heq] at hp1R
    exact hno_shortcut l1 p1 l2 p2 l3 hps hp1R
  have hys_sub_I : ∀ y, y ∈ ys → y ∈ I := by
    intro y hy
    have ⟨p, hp, hpy⟩ := g_mem_map_iff.mp hy
    rw [← hpy]; exact (gValidChain_mem_edgeR hchain p hp).2.2.1
  have hnd_ys_h : NoDup (ys.map (·.h)) :=
    g_nodup_map_of_inj (·.h) hnd_ys (fun a ha b hb hab =>
      g_inj_of_nodup_map hI.2.1 a (hys_sub_I a ha) b (hys_sub_I b hb) hab)
  have hxs_h_eq : xs.map (·.h) = x0.h :: ys.map (·.h) := gValidChain_xs_map_h hchain
  have hx0_not_ys_h : x0.h ∉ ys.map (·.h) := by
    intro hm
    have ⟨y, hy, hyh⟩ := g_mem_map_iff.mp hm
    exact hX1.2.2 y (hys_sub_I y hy) hyh
  have hnd_xs_h : NoDup (xs.map (·.h)) := by rw [hxs_h_eq]; exact .cons hx0_not_ys_h hnd_ys_h
  have hnd_xs : NoDup xs := noDup_of_map (·.h) hnd_xs_h
  let I_rem : List (GCand N m r) := I.filter (fun y => !gMemBool y ys)
  let I' : List (GCand N m r) := xs ++ I_rem
  have hI'_all : ∀ e, e ∈ I' → e ∈ gAllCands inc X := by
    intro e he
    cases g_mem_append_iff.mp he with
    | inl h1 =>
      cases g_mem_append_iff.mp h1 with
      | inl h1a =>
        have ⟨p, hp, hpe⟩ := g_mem_map_iff.mp h1a
        rw [← hpe]; exact (gValidChain_mem_edgeR hchain p hp).1
      | inr h1b =>
        cases g_mem_cons_iff.mp h1b with
        | inl heq => subst heq; exact hX2.1
        | inr hc => cases hc
    | inr h2 => exact hI.1 e (List.mem_filter.mp h2).1
  have hI'_nd_h : NoDup (I'.map (·.h)) := by
    change NoDup ((xs ++ I_rem).map (·.h))
    rw [List.map_append]
    refine g_nodup_append hnd_xs_h (g_nodup_filter_map GCand.h _ hI.2.1) ?_
    intro h hh hm
    have ⟨z, hz, hzh⟩ := g_mem_map_iff.mp hm
    have ⟨hzI, hznot_b⟩ := List.mem_filter.mp hz
    have hznot : z ∉ ys := (gMemBool_eq_false z ys).mp (g_bool_not_true hznot_b)
    rw [hxs_h_eq] at hh
    cases g_mem_cons_iff.mp hh with
    | inl hh0 => rw [hh0] at hzh; exact hX1.2.2 z hzI hzh
    | inr hhys =>
      have ⟨y, hy, hyh⟩ := g_mem_map_iff.mp hhys
      have hyz := g_inj_of_nodup_map hI.2.1 y (hys_sub_I y hy) z hzI (hyh.trans hzh.symm)
      subst hyz; exact hznot hy
  have hI'_nd : NoDup I' := noDup_of_map (·.h) hI'_nd_h
  have hI'_forest : ∀ c : Fin r, GForest (gColorFilter I' c) := by
    intro c
    let F := gColorFilter I c
    have hforF : GForest F := hI.2.2 c
    let ps_c := ps.filter (fun p => p.1.color == c)
    let qs := gRev ps_c
    have hps_c_mem : ∀ p, p ∈ ps_c → p.1 ∉ F ∧ p.2 ∈ F ∧ GOnPath F p.1.u p.1.v p.2 := by
      intro p hp
      have ⟨hp_ps, hpc⟩ := List.mem_filter.mp hp
      have hc1 : p.1.color = c := beq_iff_eq.mp hpc
      have hpR := gValidChain_mem_edgeR hchain p hp_ps
      have hc2 : p.2.color = c := hpR.2.2.2.1.symm.trans hc1
      refine ⟨fun hm => hpR.2.1 (g_mem_colorFilter_iff.mp hm).1,
              g_mem_colorFilter_iff.mpr ⟨hpR.2.2.1, hc2⟩, ?_⟩
      have hon := hpR.2.2.2.2; rw [hc1] at hon; exact hon
    have hnd_ps_fst : NoDup (ps.map Prod.fst) := by
      have hsub_nd : ∀ {l1 l2 : List (GCand N m r)}, NoDup (l1 ++ l2) → NoDup l1 := by
        intro l1 l2
        induction l1 with
        | nil => intro _; exact .nil
        | cons a l1 ih =>
          intro h; cases h with
          | cons ha hnd => exact .cons (fun hm => ha (g_mem_append_iff.mpr (Or.inl hm))) (ih hnd)
      exact hsub_nd hnd_xs
    have hnd_qs_fst : NoDup (qs.map Prod.fst) := by
      rw [g_map_rev]; exact g_nodup_rev (g_nodup_filter_map Prod.fst _ hnd_ps_fst)
    have hnd_qs_snd : NoDup (qs.map Prod.snd) := by
      rw [g_map_rev]; exact g_nodup_rev (g_nodup_filter_map Prod.snd _ hnd_ys)
    have hqs_split :
        ∀ l1 p2 l2 p1 l3, qs = l1 ++ (p2 :: (l2 ++ (p1 :: l3))) → ¬ GOnPath F p1.1.u p1.1.v p2.2 := by
      intro l1 p2 l2 p1 l3 hqs hon
      have hps_c_eq : ps_c = gRev l3 ++ (p1 :: (gRev l2 ++ (p2 :: gRev l1))) := by
        have hr := congrArg gRev hqs
        rw [gRev_rev] at hr; rw [hr]
        simp only [gRev_append, gRev, List.cons_append, List.nil_append, List.append_assoc]
      have ⟨b1, b2, b3, hps_eq⟩ :=
        g_filter_split2 (fun p : GCand N m r × GCand N m r => p.1.color == c) ps
          (gRev l3) (gRev l2) (gRev l1) p1 p2 hps_c_eq
      have hp1_in : p1 ∈ ps_c :=
        hps_c_eq.symm ▸ g_mem_append_iff.mpr (Or.inr (List.Mem.head _))
      have hp2_in : p2 ∈ ps_c :=
        hps_c_eq.symm ▸ g_mem_append_iff.mpr (Or.inr (List.Mem.tail _
          (g_mem_append_iff.mpr (Or.inr (List.Mem.head _)))))
      have ⟨hp1_ps, hp1c⟩ := List.mem_filter.mp hp1_in
      have ⟨hp2_ps, hp2c⟩ := List.mem_filter.mp hp2_in
      have hp1R := gValidChain_mem_edgeR hchain p1 hp1_ps
      have hp2R := gValidChain_mem_edgeR hchain p2 hp2_ps
      have hc1 : p1.1.color = c := beq_iff_eq.mp hp1c
      have hc2 : p2.2.color = c := hp2R.2.2.2.1.symm.trans (beq_iff_eq.mp hp2c)
      have hEdge : GEdgeR inc X I p1.1 p2.2 := by
        refine ⟨hp1R.1, hp1R.2.1, hp2R.2.2.1, hc1.trans hc2.symm, ?_⟩
        rw [hc1]; exact hon
      exact hno_shortcut b1 p1 b2 p2 b3 hps_eq hEdge
    have hchord : GChordless F qs :=
      gchordless_of_rev_split F qs (fun q hq => hps_c_mem q (g_mem_rev_iff.mp hq))
        hnd_qs_fst hnd_qs_snd hqs_split
    have ⟨hsw_for, hsw_reach, hsw_mem⟩ := gchordless_swaps_forest hforF hchord
    have hmem_iff_base :
        ∀ e, e ∈ gColorFilter I' c ↔ (e = xe ∧ xe.color = c) ∨ e ∈ gApplySwaps F qs := by
      intro e
      rw [g_mem_colorFilter_iff, hsw_mem]
      constructor
      · intro ⟨heI', hec⟩
        cases g_mem_append_iff.mp heI' with
        | inl hxs =>
          cases g_mem_append_iff.mp hxs with
          | inl hfst =>
            have ⟨p, hp, hpe⟩ := g_mem_map_iff.mp hfst
            have hp_c : p ∈ ps_c :=
              List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr (hpe.symm ▸ hec)⟩
            exact Or.inr (Or.inl (g_mem_map_iff.mpr ⟨p, g_mem_rev_iff.mpr hp_c, hpe⟩))
          | inr hxe =>
            cases g_mem_cons_iff.mp hxe with
            | inl heq => subst heq; exact Or.inl ⟨rfl, hec⟩
            | inr hc => cases hc
        | inr hrem =>
          have ⟨heI, henot_b⟩ := List.mem_filter.mp hrem
          have henot_ys : e ∉ ys := (gMemBool_eq_false e ys).mp (g_bool_not_true henot_b)
          refine Or.inr (Or.inr ⟨g_mem_colorFilter_iff.mpr ⟨heI, hec⟩, ?_⟩)
          intro hm
          have ⟨q, hq, hqe⟩ := g_mem_map_iff.mp hm
          exact henot_ys (g_mem_map_iff.mpr ⟨q, (List.mem_filter.mp (g_mem_rev_iff.mp hq)).1, hqe⟩)
      · intro h
        cases h with
        | inl hxe =>
          have ⟨heq, hxec⟩ := hxe
          subst heq
          exact ⟨g_mem_append_iff.mpr (Or.inl (g_mem_append_iff.mpr (Or.inr (List.Mem.head _)))), hxec⟩
        | inr hsw =>
          cases hsw with
          | inl hfst =>
            have ⟨q, hq, hqe⟩ := g_mem_map_iff.mp hfst
            have ⟨hq_ps, hqc⟩ := List.mem_filter.mp (g_mem_rev_iff.mp hq)
            refine ⟨g_mem_append_iff.mpr (Or.inl (g_mem_append_iff.mpr
              (Or.inl (g_mem_map_iff.mpr ⟨q, hq_ps, hqe⟩)))), ?_⟩
            rw [← hqe]; exact beq_iff_eq.mp hqc
          | inr hrem2 =>
            have ⟨heF, henot_snd⟩ := hrem2
            have ⟨heI, hec⟩ := g_mem_colorFilter_iff.mp heF
            have henot_ys : e ∉ ys := by
              intro hm
              have ⟨p, hp_ps, hpe⟩ := g_mem_map_iff.mp hm
              have hpR := gValidChain_mem_edgeR hchain p hp_ps
              have hp1c : p.1.color = c := hpR.2.2.2.1.trans (hpe.symm ▸ hec)
              have hp_c : p ∈ ps_c := List.mem_filter.mpr ⟨hp_ps, beq_iff_eq.mpr hp1c⟩
              exact henot_snd (g_mem_map_iff.mpr ⟨p, g_mem_rev_iff.mpr hp_c, hpe⟩)
            have hnb : (!gMemBool e ys) = true := by
              rw [(gMemBool_eq_false e ys).mpr henot_ys]; rfl
            exact ⟨g_mem_append_iff.mpr (Or.inr (List.mem_filter.mpr ⟨heI, hnb⟩)), hec⟩
    have hnd_col : NoDup (gColorFilter I' c) := noDup_filter _ hI'_nd
    cases decEq xe.color c with
    | isTrue hxec =>
      have hnot_reach_sw : ¬ GReach (gApplySwaps F qs) xe.u xe.v := by
        intro hr
        have hrF := (hsw_reach xe.u xe.v).mp hr
        have hx2n := hX2.2.2; rw [hxec] at hx2n; exact hx2n hrF
      refine gforest_of_equiv hnd_col (fun e => ?_) (gforest_cons hsw_for hnot_reach_sw)
      rw [g_mem_cons_iff, hmem_iff_base]
      exact ⟨fun h => by cases h with | inl h1 => exact Or.inl ⟨h1, hxec⟩ | inr h2 => exact Or.inr h2,
             fun h => by cases h with | inl h1 => exact Or.inl h1.1 | inr h2 => exact Or.inr h2⟩
    | isFalse hxec =>
      refine gforest_of_equiv hnd_col (fun e => ?_) hsw_for
      rw [hmem_iff_base]
      exact ⟨fun h => Or.inr h,
             fun h => by cases h with | inl h1 => exact absurd h1.2 hxec | inr h2 => exact h2⟩
  have hI'_indep : GCommonIndep inc X I' := ⟨hI'_all, hI'_nd_h, hI'_forest⟩
  have hlen_I' : I'.length = I.length + 1 := by
    have hI_split : (I.filter (fun y => gMemBool y ys)).length + I_rem.length = I.length := by
      dsimp [I_rem]; rw [length_filter_eq_countP, length_filter_eq_countP]
      exact countP_add_compl (fun y => gMemBool y ys) I
    have hfilt_eq_ys : (I.filter (fun y => gMemBool y ys)).length = ys.length := by
      refine g_length_eq_of_nodup_equiv (noDup_filter _ (noDup_of_map (·.h) hI.2.1)) hnd_ys ?_
      intro y; rw [List.mem_filter, gMemBool_eq_true]
      exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨hys_sub_I y h2, h2⟩⟩
    have hxs_len : xs.length = ys.length + 1 := by
      dsimp [xs, ys]; rw [List.length_append, List.length_map, List.length_map]; rfl
    dsimp [I']; rw [List.length_append]; omega
  have hx0_X : X x0.h = true := by
    have hv := (g_mem_allCands_iff inc X x0).mp hX1.1
    unfold gValidCand at hv
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).1).1
  have hx0_notI : x0.h ∉ I.map (·.h) := by
    intro hm
    have ⟨y, hyI, hyh⟩ := g_mem_map_iff.mp hm
    exact hX1.2.2 y hyI hyh
  have hmap_iff : ∀ h, h ∈ I'.map (·.h) ↔ h = x0.h ∨ h ∈ I.map (·.h) := by
    intro h
    dsimp [I']
    rw [List.map_append, g_mem_append_iff, hxs_h_eq, g_mem_cons_iff]
    constructor
    · intro hm
      cases hm with
      | inl h1 =>
        cases h1 with
        | inl h0 => exact Or.inl h0
        | inr hys =>
          have ⟨y, hy, hyh⟩ := g_mem_map_iff.mp hys
          exact Or.inr (g_mem_map_iff.mpr ⟨y, hys_sub_I y hy, hyh⟩)
      | inr hrem =>
        have ⟨z, hz, hzh⟩ := g_mem_map_iff.mp hrem
        exact Or.inr (g_mem_map_iff.mpr ⟨z, (List.mem_filter.mp hz).1, hzh⟩)
    · intro hm
      cases hm with
      | inl h0 => exact Or.inl (Or.inl h0)
      | inr hIm =>
        have ⟨z, hzI, hzh⟩ := g_mem_map_iff.mp hIm
        cases Classical.em (z ∈ ys) with
        | inl hzys => exact Or.inl (Or.inr (g_mem_map_iff.mpr ⟨z, hzys, hzh⟩))
        | inr hznys =>
          have hnb : (!gMemBool z ys) = true := by
            rw [(gMemBool_eq_false z ys).mpr hznys]; rfl
          exact Or.inr (g_mem_map_iff.mpr ⟨z, List.mem_filter.mpr ⟨hzI, hnb⟩, hzh⟩)
  exact ⟨x0.h, I', hx0_X, hx0_notI, hI'_indep, hlen_I', hmap_iff⟩

private def GReachOut {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool) (X : Fin m → Bool)
    (I : List (GCand N m r)) (x : GCand N m r) : Prop :=
  ∃ x0 ps, GX1 inc X I x0 ∧ GValidChain inc X I x0 ps x

private def GReachIn {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool) (X : Fin m → Bool)
    (I : List (GCand N m r)) (y : GCand N m r) : Prop :=
  ∃ x, GReachOut inc X I x ∧ GEdgeR inc X I x y

private theorem no_augment_dual {N m r : Nat}
    (inc : Fin r → Fin m → Fin N → Bool) (X : Fin m → Bool)
    (I : List (GCand N m r)) (hI : GCommonIndep inc X I)
    (hno : ¬ ∃ x0 ps xe, GX1 inc X I x0 ∧ GX2 inc X I xe ∧ GValidChain inc X I x0 ps xe) :
    ∃ p : Fin r → Fin N → Fin N,
      (∀ c : Fin r, ∀ u : Fin N, (p c u).val ≤ u.val) ∧
      (∀ c : Fin r, ∀ v : Fin N,
        (∀ h u, inc c h u = true → inc c h v = true → u = v) → p c v = v) ∧
      sumFin r (fun c => N - numParts (p c)) + eCross inc X p ≤ I.length := by
  let inR (y : GCand N m r) : Bool := gPropBool (GReachIn inc X I y)
  let R (c : Fin r) : List (GCand N m r) := (gColorFilter I c).filter inR
  let p (c : Fin r) : Fin N → Fin N := gCompRep (R c)
  have hforR : ∀ c : Fin r, GForest (R c) := fun c =>
    gforest_of_subset (noDup_filter _ (hI.2.2 c).1) (fun e he => (List.mem_filter.mp he).1) (hI.2.2 c)
  have hcntR : ∀ c : Fin r, numParts (p c) + (R c).length = N := fun c =>
    g_forest_numParts_add_length (R c) (hforR c)
  have hI_inR : I.countP inR = sumFin r (fun c => N - numParts (p c)) := by
    rw [← g_sumFin_countP_colorFilter inR I]
    apply sumFin_congr
    intro c
    have hc := hcntR c
    dsimp only [R] at hc
    omega
  have hreachOut_same : ∀ x, GReachOut inc X I x → p x.color x.u = p x.color x.v := by
    intro x hxR
    have ⟨x0, ps, hX1, hc⟩ := hxR
    have ⟨hx_all, hx_out⟩ := gValidChain_end_out hc
    have hnotX2 : ¬ GX2 inc X I x := fun hx2 => hno ⟨x0, ps, x, hX1, hx2, hc⟩
    have hreach_Ic : GReach (gColorFilter I x.color) x.u x.v := by
      cases Classical.em (GReach (gColorFilter I x.color) x.u x.v) with
      | inl hr => exact hr
      | inr hnr => exact absurd ⟨hx_all, hx_out, hnr⟩ hnotX2
    let D := (gColorFilter I x.color).filter (fun y => !inR y)
    have hdel_reach : GReach (gDelList D (gColorFilter I x.color)) x.u x.v := by
      apply greach_delList D (gColorFilter I x.color) (hI.2.2 x.color) hreach_Ic
      intro y hyD hyIc
      have hnot_inR : ¬ GReachIn inc X I y :=
        (gPropBool_eq_false _).mp (g_bool_not_true (List.mem_filter.mp hyD).2)
      have ⟨hyI, hyc⟩ := g_mem_colorFilter_iff.mp hyIc
      have hnotEdgeR : ¬ GEdgeR inc X I x y := fun hE => hnot_inR ⟨x, hxR, hE⟩
      cases Classical.em (GReach (delElem y (gColorFilter I x.color)) x.u x.v) with
      | inl hr => exact hr
      | inr hnr => exact absurd ⟨hx_all, hx_out, hyI, hyc.symm, hreach_Ic, hyIc, hnr⟩ hnotEdgeR
    have hsub_R : ∀ e, e ∈ gDelList D (gColorFilter I x.color) → e ∈ R x.color := by
      intro e he
      have ⟨heIc, henotD⟩ := (g_mem_delList_iff D (gColorFilter I x.color) e).mp he
      cases hin : inR e
      · exfalso; exact henotD (List.mem_filter.mpr ⟨heIc, by simp [hin]⟩)
      · exact List.mem_filter.mpr ⟨heIc, hin⟩
    exact (gCompRep_eq_iff (R x.color) x.u x.v).mpr (greach_mono hsub_R hdel_reach)
  have hcross_witness :
      ∀ x, x ∈ gAllCands inc X → p x.color x.u ≠ p x.color x.v →
        ∃ y, y ∈ I ∧ y.h = x.h ∧ inR y = false := by
    intro x hx_all hne
    cases Classical.em (x ∈ I) with
    | inl hxI =>
      refine ⟨x, hxI, rfl, ?_⟩
      cases hin : inR x
      · rfl
      · exfalso; apply hne
        have hxRc : x ∈ R x.color :=
          List.mem_filter.mpr ⟨g_mem_colorFilter_iff.mpr ⟨hxI, rfl⟩, hin⟩
        exact (gCompRep_eq_iff (R x.color) x.u x.v).mpr (greach_step_u_v hxRc)
    | inr hxnotI =>
      have hnot_out : ¬ GReachOut inc X I x := fun h => hne (hreachOut_same x h)
      have hnot_X1 : ¬ GX1 inc X I x := fun h => hnot_out ⟨x, [], h, GValidChain.nil rfl h.1 h.2.1⟩
      have ⟨y, hyI, hyh⟩ : ∃ y, y ∈ I ∧ y.h = x.h := by
        cases Classical.em (∃ y, y ∈ I ∧ y.h = x.h) with
        | inl hex => exact hex
        | inr hno_y =>
          exfalso; apply hnot_X1
          exact ⟨hx_all, hxnotI, fun y hyI hyh => hno_y ⟨y, hyI, hyh⟩⟩
      refine ⟨y, hyI, hyh, ?_⟩
      cases hin : inR y
      · rfl
      · exfalso
        have ⟨x1, ⟨x0, ps, hX1, hc⟩, hR⟩ := (gPropBool_eq_true _).mp hin
        have hL : GEdgeL inc X I y x := ⟨hyI, hx_all, hxnotI, hyh⟩
        exact hnot_out ⟨x0, ps ++ [(x1, y)], hX1,
          gValidChain_append hc (GValidChain.cons rfl hR hL (GValidChain.nil rfl hx_all hxnotI))⟩
  let outH : List (Fin m) := (I.filter (fun y => !inR y)).map (·.h)
  have hcross_sub :
      ∀ h, h ∈ (List.finRange m).filter (fun h => X h && crossesAny inc p h) → h ∈ outH := by
    intro h hh
    have ⟨hXh, hca⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hh).2
    have ⟨col, _, hcp⟩ := (g_list_any_eq_true _ _).mp hca
    have ⟨u, v, hu, hv, hne⟩ := (crossesPart_iff (inc col) (p col) h).mp hcp
    have huv_ne : u.val ≠ v.val := fun heq => hne (congrArg (p col) (Fin.ext heq))
    have ⟨a, b, hab_lt, ha_inc, hb_inc, hab_ne⟩ :
        ∃ a b : Fin N, a.val < b.val ∧ inc col h a = true ∧ inc col h b = true ∧
          p col a ≠ p col b := by
      cases Nat.lt_or_ge u.val v.val with
      | inl hlt => exact ⟨u, v, hlt, hu, hv, hne⟩
      | inr hge => exact ⟨v, u, by omega, hv, hu, fun heq => hne heq.symm⟩
    let x : GCand N m r := ⟨h, col, a, b⟩
    have hx_all : x ∈ gAllCands inc X := by
      rw [g_mem_allCands_iff]; unfold gValidCand
      simp [x, hXh, decide_eq_true hab_lt, ha_inc, hb_inc]
    have ⟨y, hyI, hyh, hynot⟩ := hcross_witness x hx_all hab_ne
    exact g_mem_map_iff.mpr ⟨y, List.mem_filter.mpr ⟨hyI, by simp [hynot]⟩, hyh⟩
  have heCross_le : eCross inc X p ≤ I.countP (fun y => !inR y) := by
    unfold eCross
    rw [← length_filter_eq_countP, ← length_filter_eq_countP]
    have hle := g_length_le_of_nodup_subset (noDup_filter _ (noDup_finRange m)) hcross_sub
    dsimp [outH] at hle; rw [List.length_map] at hle; exact hle
  have hI_tot := countP_add_compl inR I
  refine ⟨p, fun c u => gCompRep_le_self (R c) u, ?_, by omega⟩
  intro c v hiso
  apply gCompRep_isolated (R c) v
  intro e he
  have heI := (g_mem_colorFilter_iff.mp (List.mem_filter.mp he).1).1
  have hec := (g_mem_colorFilter_iff.mp (List.mem_filter.mp he).1).2
  have hv := (g_mem_allCands_iff inc X e).mp (hI.1 e heI)
  unfold gValidCand at hv
  have ⟨hv1, hinc_v⟩ := Bool.and_eq_true_iff.mp hv
  have ⟨hv2, hinc_u⟩ := Bool.and_eq_true_iff.mp hv1
  have ⟨_, hlt_b⟩ := Bool.and_eq_true_iff.mp hv2
  have hlt : e.u.val < e.v.val := of_decide_eq_true hlt_b
  rw [hec] at hinc_u hinc_v
  exact ⟨fun hu => by have := hiso e.h e.v hinc_v (hu ▸ hinc_u); subst this; omega,
         fun hv' => by have := hiso e.h e.u hinc_u (hv' ▸ hinc_v); subst this; omega⟩

private theorem commonIndep_le_dual {N m r : Nat}
    (inc : Fin r → Fin m → Fin N → Bool) (X : Fin m → Bool)
    (I : List (GCand N m r)) (hI : GCommonIndep inc X I)
    (p : Fin r → Fin N → Fin N) :
    I.length ≤ sumFin r (fun c => N - numParts (p c)) + eCross inc X p := by
  let isCross (e : GCand N m r) : Bool := p e.color e.u != p e.color e.v
  have hsplit := countP_add_compl isCross I
  have hcross_le : I.countP isCross ≤ eCross inc X p := by
    unfold eCross
    rw [← length_filter_eq_countP, ← length_filter_eq_countP]
    have hnd : NoDup ((I.filter isCross).map (·.h)) := g_nodup_filter_map GCand.h isCross hI.2.1
    have hsub : ∀ h, h ∈ (I.filter isCross).map (·.h) →
        h ∈ (List.finRange m).filter (fun h => X h && crossesAny inc p h) := by
      intro h hh
      have ⟨e, he, heh⟩ := g_mem_map_iff.mp hh
      subst heh
      have ⟨heI, hecr⟩ := List.mem_filter.mp he
      have hv := (g_mem_allCands_iff inc X e).mp (hI.1 e heI)
      unfold gValidCand at hv
      have ⟨hv1, hinc_v⟩ := Bool.and_eq_true_iff.mp hv
      have ⟨hv2, hinc_u⟩ := Bool.and_eq_true_iff.mp hv1
      have ⟨hXh, _⟩ := Bool.and_eq_true_iff.mp hv2
      have hne : p e.color e.u ≠ p e.color e.v := (g_fin_bne_iff _ _).mp hecr
      have hcp : crossesPart (inc e.color) (p e.color) e.h = true :=
        (crossesPart_iff (inc e.color) (p e.color) e.h).mpr ⟨e.u, e.v, hinc_u, hinc_v, hne⟩
      have hca : crossesAny inc p e.h = true :=
        (g_list_any_eq_true _ _).mpr ⟨e.color, mem_finRange e.color, hcp⟩
      exact List.mem_filter.mpr ⟨mem_finRange e.h, Bool.and_eq_true_iff.mpr ⟨hXh, hca⟩⟩
    have hle := g_length_le_of_nodup_subset hnd hsub
    rw [List.length_map] at hle
    exact hle
  have hstay_le : I.countP (fun e => !isCross e) ≤ sumFin r (fun c => N - numParts (p c)) := by
    rw [← g_sumFin_countP_colorFilter (fun e => !isCross e) I]
    apply sumFin_le
    intro c
    let Fc := (gColorFilter I c).filter (fun e => !isCross e)
    have hfor : GForest Fc :=
      gforest_of_subset (noDup_filter _ (hI.2.2 c).1) (fun e he => (List.mem_filter.mp he).1) (hI.2.2 c)
    have hcnt := g_forest_numParts_add_length Fc hfor
    have hstay : ∀ e ∈ Fc, p c e.u = p c e.v := by
      intro e he
      have ⟨heIc, hncr⟩ := List.mem_filter.mp he
      have hec := (g_mem_colorFilter_iff.mp heIc).2
      have hcr_f : isCross e = false := g_bool_not_true hncr
      dsimp only [isCross] at hcr_f
      rw [hec] at hcr_f
      cases decEq (p c e.u) (p c e.v) with
      | isTrue heq => exact heq
      | isFalse hne => rw [(g_fin_bne_iff _ _).mpr hne] at hcr_f; cases hcr_f
    have hnp := g_numParts_le_compRep Fc (p c) hstay
    dsimp only [Fc] at hcnt hnp
    omega
  omega

/-! ## 6. Equivalence Between `UnionIndep` and `GCommonIndep`, and `loreaUnionMatroid` -/

private def gToTrimEdge {N m r : Nat} (c : GCand N m r) : Fin m × Fin N × Fin N :=
  (c.h, c.u, c.v)

private def gOrientTrim {N m r : Nat} (c : Fin r) (t : Fin m × Fin N × Fin N) : GCand N m r :=
  if t.2.1.val < t.2.2.val then ⟨t.1, c, t.2.1, t.2.2⟩ else ⟨t.1, c, t.2.2, t.2.1⟩

private theorem gToTrimEdge_inj_same_color {N m r : Nat} {c : Fin r} {e1 e2 : GCand N m r}
    (hc1 : e1.color = c) (hc2 : e2.color = c) (heq : gToTrimEdge e1 = gToTrimEdge e2) :
    e1 = e2 := by
  cases e1 with
  | mk h1 c1 u1 v1 =>
    cases e2 with
    | mk h2 c2 u2 v2 =>
      unfold gToTrimEdge at heq; dsimp only at hc1 hc2 heq
      injection heq with hh huv; injection huv with hu hv
      have hcol : c1 = c2 := hc1.trans hc2.symm
      subst hh; subst hcol; subst hu; subst hv; rfl

private theorem g_map_delElem_of_inj {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    (f : α → β) {a : α} :
    ∀ {l : List α}, (∀ x, x ∈ l → f x = f a → x = a) →
      (delElem a l).map f = delElem (f a) (l.map f)
  | [], _ => rfl
  | x :: xs, hinj => by
    change (if x = a then delElem a xs else x :: delElem a xs).map f =
      if f x = f a then delElem (f a) (xs.map f) else f x :: delElem (f a) (xs.map f)
    cases decEq x a with
    | isTrue hxa =>
      rw [ite_eq_left hxa, ite_eq_left (congrArg f hxa)]
      exact g_map_delElem_of_inj f (fun y hy => hinj y (List.Mem.tail _ hy))
    | isFalse hxa =>
      have hfne : f x ≠ f a := fun h => hxa (hinj x (List.Mem.head _) h)
      rw [ite_eq_right hxa, ite_eq_right hfne]
      exact congrArg (f x :: ·) (g_map_delElem_of_inj f (fun y hy => hinj y (List.Mem.tail _ hy)))

private theorem greach_to_trimReach {N m r : Nat} {F : List (GCand N m r)} {x y : Fin N}
    (h : GReach F x y) : TrimReach (F.map gToTrimEdge) x y := by
  induction h with
  | refl z => exact TrimReach.refl z
  | step e he hlink _ ih =>
    exact TrimReach.step (gToTrimEdge e) (g_mem_map_iff.mpr ⟨e, he, rfl⟩) hlink ih

private theorem trimReach_to_greach {N m r : Nat} {F : List (GCand N m r)} {x y : Fin N}
    (h : TrimReach (F.map gToTrimEdge) x y) : GReach F x y := by
  induction h with
  | refl z => exact GReach.refl z
  | step t ht hlink _ ih =>
    have ⟨e, he, hte⟩ := g_mem_map_iff.mp ht
    subst hte
    exact GReach.step e he hlink ih

private theorem gforest_to_trimAcyclic {N m r : Nat} {F : List (GCand N m r)} {c : Fin r}
    (hcol : ∀ e, e ∈ F → e.color = c) (hfor : GForest F) : TrimAcyclic (F.map gToTrimEdge) := by
  refine ⟨g_nodup_map_of_inj gToTrimEdge hfor.1 (fun a ha b hb hab =>
    gToTrimEdge_inj_same_color (hcol a ha) (hcol b hb) hab), ?_⟩
  intro t ht hreach
  have ⟨e, he, hte⟩ := g_mem_map_iff.mp ht
  subst hte
  have hdel : (delElem e F).map gToTrimEdge = delElem (gToTrimEdge e) (F.map gToTrimEdge) :=
    g_map_delElem_of_inj gToTrimEdge (fun x hx hfx =>
      gToTrimEdge_inj_same_color (hcol x hx) (hcol e he) hfx)
  rw [← hdel] at hreach
  exact hfor.2 e he (trimReach_to_greach hreach)

private theorem greach_orient_to_trimReach {N m r : Nat} {c : Fin r}
    {T : List (Fin m × Fin N × Fin N)} {x y : Fin N}
    (h : GReach (T.map (gOrientTrim c)) x y) : TrimReach T x y := by
  induction h with
  | refl z => exact TrimReach.refl z
  | step e he hlink _ ih =>
    have ⟨t, ht, hte⟩ := g_mem_map_iff.mp he
    subst hte
    unfold gOrientTrim at hlink
    split at hlink
    · exact TrimReach.step t ht hlink ih
    · cases hlink with
      | inl h1 => exact TrimReach.step t ht (Or.inr ⟨h1.2, h1.1⟩) ih
      | inr h2 => exact TrimReach.step t ht (Or.inl ⟨h2.2, h2.1⟩) ih

private theorem trimAcyclic_to_gforest {N m r : Nat} {c : Fin r}
    {T : List (Fin m × Fin N × Fin N)}
    (hnd_h : NoDup (T.map Prod.fst)) (hacyc : TrimAcyclic T) :
    GForest (T.map (gOrientTrim c)) := by
  have hinj : ∀ a ∈ T, ∀ b ∈ T, gOrientTrim c a = gOrientTrim c b → a = b := by
    intro a ha b hb hab
    have hh : a.1 = b.1 := by
      have h1 := congrArg GCand.h hab
      unfold gOrientTrim at h1
      split at h1 <;> split at h1 <;> exact h1
    exact g_inj_of_nodup_map hnd_h a ha b hb hh
  refine ⟨g_nodup_map_of_inj (gOrientTrim c) hacyc.1 hinj, ?_⟩
  intro e he hreach
  have ⟨t, ht, hte⟩ := g_mem_map_iff.mp he
  subst hte
  have hdel : (delElem t T).map (gOrientTrim c) = delElem (gOrientTrim c t) (T.map (gOrientTrim c)) :=
    g_map_delElem_of_inj (gOrientTrim c) (fun x hx hfx => hinj x hx t ht hfx)
  rw [← hdel] at hreach
  have htr := greach_orient_to_trimReach hreach
  unfold gOrientTrim at htr
  split at htr
  · exact hacyc.2 t ht htr
  · have hsymm : ∀ {a b : Fin N}, TrimReach (delElem t T) a b → TrimReach (delElem t T) b a := by
      intro a b hr
      induction hr with
      | refl z => exact TrimReach.refl z
      | step e' he' hl' _ ih =>
        have htrans : ∀ {u v w : Fin N}, TrimReach (delElem t T) u v →
            TrimReach (delElem t T) v w → TrimReach (delElem t T) u w := by
          intro u v w h1 h2
          induction h1 with
          | refl _ => exact h2
          | step e'' he'' hl'' _ ih'' => exact TrimReach.step e'' he'' hl'' (ih'' h2)
        cases hl' with
        | inl h1 => exact htrans ih (TrimReach.step e' he' (Or.inr h1) (TrimReach.refl _))
        | inr h2 => exact htrans ih (TrimReach.step e' he' (Or.inl h2) (TrimReach.refl _))
    exact hacyc.2 t ht (hsymm htr)

private theorem unionIndep_iff_commonIndep {N m r : Nat}
    (inc : Fin r → Fin m → Fin N → Bool) (A : Fin m → Bool) :
    UnionIndep inc A ↔
      ∃ I : List (GCand N m r),
        GCommonIndep inc setUniv I ∧ ∀ h : Fin m, A h = true ↔ h ∈ I.map (·.h) := by
  constructor
  · intro ⟨T, hval, hnd, hdisj, hacyc, hA⟩
    let I : List (GCand N m r) :=
      gConcatMap (fun c => (T c).map (gOrientTrim c)) (List.finRange r)
    have hmem_I : ∀ e, e ∈ I ↔ ∃ t, t ∈ T e.color ∧ gOrientTrim e.color t = e := by
      intro e
      unfold I
      rw [g_mem_concatMap_iff]
      constructor
      · intro ⟨c, _, hec⟩
        have ⟨t, ht, hte⟩ := g_mem_map_iff.mp hec
        have hcol : e.color = c := by
          rw [← hte]; unfold gOrientTrim; split <;> rfl
        subst hcol
        exact ⟨t, ht, hte⟩
      · intro ⟨t, ht, hte⟩
        exact ⟨e.color, mem_finRange e.color, g_mem_map_iff.mpr ⟨t, ht, hte⟩⟩
    have hI_all : ∀ e, e ∈ I → e ∈ gAllCands inc setUniv := by
      intro e he
      have ⟨t, ht, hte⟩ := (hmem_I e).mp he
      have ⟨hu, hv, hne⟩ := hval e.color t ht
      rw [g_mem_allCands_iff, ← hte]
      unfold gOrientTrim gValidCand setUniv
      cases Nat.lt_or_ge t.2.1.val t.2.2.val with
      | inl hlt =>
        rw [ite_eq_left hlt]; dsimp only
        simp [decide_eq_true hlt, hu, hv]
      | inr hge =>
        have hnot : ¬ (t.2.1.val < t.2.2.val) := by omega
        have hlt2 : t.2.2.val < t.2.1.val := by
          have hvne : t.2.1.val ≠ t.2.2.val := fun h => hne (Fin.ext h)
          omega
        rw [ite_eq_right hnot]; dsimp only
        simp [decide_eq_true hlt2, hu, hv]
    have hI_nd_h : NoDup (I.map (·.h)) := by
      have hconcat : ∀ (cs : List (Fin r)), NoDup cs →
          NoDup ((gConcatMap (fun c => (T c).map (gOrientTrim c)) cs).map (·.h)) := by
        intro cs
        induction cs with
        | nil => intro _; exact .nil
        | cons c cs ih =>
          intro hcs
          cases hcs with
          | cons hcnot hcs' =>
            change NoDup (((T c).map (gOrientTrim c) ++
              gConcatMap (fun c => (T c).map (gOrientTrim c)) cs).map (·.h))
            rw [List.map_append]
            have h1 : ((T c).map (gOrientTrim c)).map (·.h) = (T c).map Prod.fst := by
              rw [List.map_map]
              have hfun : ((fun x : GCand N m r => x.h) ∘ gOrientTrim c) = Prod.fst := by
                funext t; dsimp only [Function.comp, gOrientTrim]; split <;> rfl
              rw [hfun]
            rw [h1]
            refine g_nodup_append (hnd c) (ih hcs') ?_
            intro h hh1 hh2
            have ⟨t1, ht1, ht1h⟩ := g_mem_map_iff.mp hh1
            have ⟨e2, he2, he2h⟩ := g_mem_map_iff.mp hh2
            have ⟨c2, hc2cs, he2c⟩ := g_mem_concatMap_iff.mp he2
            have ⟨t2, ht2, ht2e⟩ := g_mem_map_iff.mp he2c
            have hne_c : c ≠ c2 := fun heq => hcnot (heq ▸ hc2cs)
            have ht2h : t2.1 = e2.h := by
              rw [← ht2e]; unfold gOrientTrim; split <;> rfl
            exact hdisj c c2 hne_c t1 ht1 t2 ht2 (ht1h.trans (he2h.symm.trans ht2h.symm))
      exact hconcat (List.finRange r) (noDup_finRange r)
    have hI_for : ∀ c : Fin r, GForest (gColorFilter I c) := by
      intro c
      have hnd_col : NoDup (gColorFilter I c) := noDup_filter _ (noDup_of_map (·.h) hI_nd_h)
      refine gforest_of_equiv hnd_col (fun e => ?_) (trimAcyclic_to_gforest (c := c) (hnd c) (hacyc c))
      rw [g_mem_colorFilter_iff, hmem_I]
      constructor
      · intro he
        have ⟨t, ht, hte⟩ := g_mem_map_iff.mp he
        have hcol : e.color = c := by rw [← hte]; unfold gOrientTrim; split <;> rfl
        exact ⟨⟨t, hcol ▸ ht, by subst hcol; exact hte⟩, hcol⟩
      · intro ⟨⟨t, ht, hte⟩, hcol⟩
        subst hcol
        exact g_mem_map_iff.mpr ⟨t, ht, hte⟩
    refine ⟨I, ⟨hI_all, hI_nd_h, hI_for⟩, fun h => ?_⟩
    rw [hA h]
    constructor
    · intro ⟨c, hc⟩
      have ⟨t, ht, hth⟩ := g_mem_map_iff.mp hc
      refine g_mem_map_iff.mpr ⟨gOrientTrim c t, ?_, ?_⟩
      · unfold I; rw [g_mem_concatMap_iff]
        exact ⟨c, mem_finRange c, g_mem_map_iff.mpr ⟨t, ht, rfl⟩⟩
      · rw [← hth]; unfold gOrientTrim; split <;> rfl
    · intro hm
      have ⟨e, he, heh⟩ := g_mem_map_iff.mp hm
      have ⟨t, ht, hte⟩ := (hmem_I e).mp he
      have hth : t.1 = h := by
        rw [← heh, ← hte]; unfold gOrientTrim; split <;> rfl
      exact ⟨e.color, g_mem_map_iff.mpr ⟨t, ht, hth⟩⟩
  · intro ⟨I, hI, hA⟩
    let T (c : Fin r) : List (Fin m × Fin N × Fin N) := (gColorFilter I c).map gToTrimEdge
    refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
    · intro c t ht
      have ⟨e, he, hte⟩ := g_mem_map_iff.mp ht
      subst hte
      have ⟨heI, hec⟩ := g_mem_colorFilter_iff.mp he
      have hv := (g_mem_allCands_iff inc setUniv e).mp (hI.1 e heI)
      unfold gValidCand at hv
      have ⟨hv1, hinc_v⟩ := Bool.and_eq_true_iff.mp hv
      have ⟨hv2, hinc_u⟩ := Bool.and_eq_true_iff.mp hv1
      have ⟨_, hlt_b⟩ := Bool.and_eq_true_iff.mp hv2
      have hlt : e.u.val < e.v.val := of_decide_eq_true hlt_b
      rw [hec] at hinc_u hinc_v
      exact ⟨hinc_u, hinc_v, fun huv => by dsimp only [gToTrimEdge] at huv; have := congrArg Fin.val huv; omega⟩
    · intro c
      dsimp only [T]; rw [List.map_map]
      exact g_nodup_filter_map GCand.h _ hI.2.1
    · intro c1 c2 hne t1 ht1 t2 ht2 heq
      have ⟨e1, he1, ht1e⟩ := g_mem_map_iff.mp ht1
      have ⟨e2, he2, ht2e⟩ := g_mem_map_iff.mp ht2
      subst ht1e; subst ht2e
      have ⟨he1I, he1c⟩ := g_mem_colorFilter_iff.mp he1
      have ⟨he2I, he2c⟩ := g_mem_colorFilter_iff.mp he2
      have he12 := g_inj_of_nodup_map hI.2.1 e1 he1I e2 he2I heq
      subst he12; exact hne (he1c.symm.trans he2c)
    · intro c
      exact gforest_to_trimAcyclic (fun e he => (g_mem_colorFilter_iff.mp he).2) (hI.2.2 c)
    · intro h
      rw [hA h]
      constructor
      · intro hm
        have ⟨e, heI, heh⟩ := g_mem_map_iff.mp hm
        exact ⟨e.color, g_mem_map_iff.mpr
          ⟨gToTrimEdge e, g_mem_map_iff.mpr ⟨e, g_mem_colorFilter_iff.mpr ⟨heI, rfl⟩, rfl⟩, heh⟩⟩
      · intro ⟨c, hc⟩
        have ⟨t, ht, hth⟩ := g_mem_map_iff.mp hc
        have ⟨e, he, hte⟩ := g_mem_map_iff.mp ht
        subst hte
        exact g_mem_map_iff.mpr ⟨e, (g_mem_colorFilter_iff.mp he).1, hth⟩

private theorem length_eq_setCard_of_map_h {N m r : Nat}
    {I : List (GCand N m r)} (hnd : NoDup (I.map (·.h))) {A : Fin m → Bool}
    (hA : ∀ h : Fin m, A h = true ↔ h ∈ I.map (·.h)) :
    I.length = setCard A := by
  unfold setCard
  rw [← length_filter_eq_countP, ← List.length_map (f := GCand.h)]
  apply g_length_eq_of_nodup_equiv hnd (noDup_filter A (noDup_finRange m))
  intro h
  rw [List.mem_filter]
  exact ⟨fun hm => ⟨mem_finRange h, (hA h).mpr hm⟩, fun ⟨_, ha⟩ => (hA h).mp ha⟩

/-- The union of `r` Lorea hypergraphic matroids on `Fin m` is a `Matroid m`. -/
def loreaUnionMatroid {N m r : Nat} (inc : Fin r → Fin m → Fin N → Bool) : Matroid m where
  Indep := UnionIndep inc
  indep_empty := (unionIndep_iff_commonIndep inc setEmpty).mpr
    ⟨[], gCommonIndep_nil inc setUniv, fun _ => ⟨fun h => (by cases h), fun h => (nomatch h)⟩⟩
  indep_subset := fun A B hsub hB => by
    have ⟨IB, hIB, hBmap⟩ := (unionIndep_iff_commonIndep inc B).mp hB
    let IA := IB.filter (fun e => A e.h)
    refine (unionIndep_iff_commonIndep inc A).mpr ⟨IA, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he; exact hIB.1 e (List.mem_filter.mp he).1
    · exact g_nodup_filter_map GCand.h _ hIB.2.1
    · intro c
      have hnd : NoDup (gColorFilter IA c) :=
        noDup_filter _ (noDup_filter _ (noDup_of_map (·.h) hIB.2.1))
      exact gforest_of_subset hnd
        (fun e he => g_mem_colorFilter_iff.mpr
          ⟨(List.mem_filter.mp (g_mem_colorFilter_iff.mp he).1).1,
           (g_mem_colorFilter_iff.mp he).2⟩)
        (hIB.2.2 c)
    · intro h
      constructor
      · intro hAh
        have hBm : h ∈ IB.map (·.h) := (hBmap h).mp (hsub h hAh)
        have ⟨e, heIB, heh⟩ := g_mem_map_iff.mp hBm
        exact g_mem_map_iff.mpr ⟨e, List.mem_filter.mpr ⟨heIB, heh.symm ▸ hAh⟩, heh⟩
      · intro hm
        have ⟨e, heIA, heh⟩ := g_mem_map_iff.mp hm
        rw [← heh]; exact (List.mem_filter.mp heIA).2
  indep_exchange := fun A B hA hB hlt => by
    have ⟨IA, hIA, hAmap⟩ := (unionIndep_iff_commonIndep inc A).mp hA
    have ⟨IB, hIB, hBmap⟩ := (unionIndep_iff_commonIndep inc B).mp hB
    have hlenA : IA.length = setCard A := length_eq_setCard_of_map_h hIA.2.1 hAmap
    have hlenB : IB.length = setCard B := length_eq_setCard_of_map_h hIB.2.1 hBmap
    let X : Fin m → Bool := setUnion A B
    have hIA_X : GCommonIndep inc X IA := by
      refine ⟨fun e he => ?_, hIA.2.1, hIA.2.2⟩
      have hv := (g_mem_allCands_iff inc setUniv e).mp (hIA.1 e he)
      rw [g_mem_allCands_iff]; unfold gValidCand at hv ⊢
      have hAe : A e.h = true := (hAmap e.h).mpr (g_mem_map_iff.mpr ⟨e, he, rfl⟩)
      have hXe : X e.h = true := by unfold X setUnion; rw [hAe]; rfl
      simp [hXe, setUniv] at hv ⊢; exact hv
    have hIB_X : GCommonIndep inc X IB := by
      refine ⟨fun e he => ?_, hIB.2.1, hIB.2.2⟩
      have hv := (g_mem_allCands_iff inc setUniv e).mp (hIB.1 e he)
      rw [g_mem_allCands_iff]; unfold gValidCand at hv ⊢
      have hBe : B e.h = true := (hBmap e.h).mpr (g_mem_map_iff.mpr ⟨e, he, rfl⟩)
      have hXe : X e.h = true := by unfold X setUnion; rw [hBe, Bool.or_true]
      simp [hXe, setUniv] at hv ⊢; exact hv
    have hex : ∃ x0 ps xe, GX1 inc X IA x0 ∧ GX2 inc X IA xe ∧ GValidChain inc X IA x0 ps xe := by
      cases Classical.em (∃ x0 ps xe, GX1 inc X IA x0 ∧ GX2 inc X IA xe ∧ GValidChain inc X IA x0 ps xe) with
      | inl h => exact h
      | inr hno =>
        exfalso
        have ⟨p, _, _, hdualA⟩ := no_augment_dual inc X IA hIA_X hno
        have hdualB := commonIndep_le_dual inc X IB hIB_X p
        omega
    have ⟨e0, I', hXe0, he0not, hI'X, _, hI'map⟩ := augment_step hIA_X hex
    have hAe0 : A e0 = false := by
      cases h : A e0
      · rfl
      · exact absurd ((hAmap e0).mp h) he0not
    have hBe0 : B e0 = true := by
      unfold X setUnion at hXe0; rw [hAe0, Bool.false_or] at hXe0; exact hXe0
    have hI'_univ : GCommonIndep inc setUniv I' := by
      refine ⟨fun e he => ?_, hI'X.2.1, hI'X.2.2⟩
      have hv := (g_mem_allCands_iff inc X e).mp (hI'X.1 e he)
      rw [g_mem_allCands_iff]; unfold gValidCand at hv ⊢; unfold setUniv
      have ⟨hv1, h4⟩ := Bool.and_eq_true_iff.mp hv
      have ⟨hv2, h3⟩ := Bool.and_eq_true_iff.mp hv1
      have ⟨_, h2⟩ := Bool.and_eq_true_iff.mp hv2
      simp [h2, h3, h4]
    refine ⟨e0, hBe0, hAe0, (unionIndep_iff_commonIndep inc (setInsert e0 A)).mpr ⟨I', hI'_univ, ?_⟩⟩
    intro h
    rw [hI'map h, ← hAmap h]
    unfold setInsert
    rw [Bool.or_eq_true_iff, beq_iff_eq]

/-- Lorea's hypergraphic matroid (`r = 1` specialization of `loreaUnionMatroid`). -/
def loreaMatroid {n m : Nat} (inc : Fin m → Fin n → Bool) : Matroid m :=
  loreaUnionMatroid (r := 1) (fun _ => inc)

/-! ## 7. Exact Rank Formulas, Polymatroid Dominance `(EU)`, and Base-to-Trees -/

theorem loreaUnion_rank_le_dual {N m r : Nat}
    (inc : Fin r → Fin m → Fin N → Bool) (X : Fin m → Bool)
    (p : Fin r → Fin N → Fin N) :
    (loreaUnionMatroid inc).rank X ≤
      sumFin r (fun c => N - numParts (p c)) + eCross inc X p := by
  have ⟨A, hsub, hAind, hAcard⟩ := Matroid.exists_indep_subset_eq_rank (loreaUnionMatroid inc) X
  have ⟨I, hI, hAmap⟩ := (unionIndep_iff_commonIndep inc A).mp hAind
  have hlen : I.length = setCard A := length_eq_setCard_of_map_h hI.2.1 hAmap
  have hIX : GCommonIndep inc X I := by
    refine ⟨fun e he => ?_, hI.2.1, hI.2.2⟩
    have hv := (g_mem_allCands_iff inc setUniv e).mp (hI.1 e he)
    rw [g_mem_allCands_iff]; unfold gValidCand at hv ⊢
    have hAe : A e.h = true := (hAmap e.h).mpr (g_mem_map_iff.mpr ⟨e, he, rfl⟩)
    have hXe : X e.h = true := hsub e.h hAe
    simp [hXe, setUniv] at hv ⊢; exact hv
  rw [← hAcard, ← hlen]
  exact commonIndep_le_dual inc X I hIX p

theorem loreaUnion_rank_eq_min_partitions {N m r : Nat}
    (inc : Fin r → Fin m → Fin N → Bool) (X : Fin m → Bool) :
    ∃ p : Fin r → Fin N → Fin N,
      (∀ c : Fin r, ∀ u : Fin N, (p c u).val ≤ u.val) ∧
      (∀ c : Fin r, ∀ v : Fin N,
        (∀ h u, inc c h u = true → inc c h v = true → u = v) → p c v = v) ∧
      sumFin r (fun c => N - numParts (p c)) + eCross inc X p =
        (loreaUnionMatroid inc).rank X := by
  have ⟨I, hI, hmax⟩ :=
    g_exists_max_of_bounded (GCommonIndep inc X) List.length m
      ⟨[], gCommonIndep_nil inc X⟩ (gCommonIndep_length_le inc X)
  have hno : ¬ ∃ x0 ps xe, GX1 inc X I x0 ∧ GX2 inc X I xe ∧ GValidChain inc X I x0 ps xe := by
    intro hex
    have ⟨_, I', _, _, hI', hlen', _⟩ := augment_step hI hex
    have := hmax I' hI'; omega
  have ⟨p, hple, hpiso, hdual⟩ := no_augment_dual inc X I hI hno
  let A : Fin m → Bool := fun h => gPropBool (h ∈ I.map (·.h))
  have hAmap : ∀ h, A h = true ↔ h ∈ I.map (·.h) := fun h => gPropBool_eq_true _
  have hI_univ : GCommonIndep inc setUniv I := by
    refine ⟨fun e he => ?_, hI.2.1, hI.2.2⟩
    have hv := (g_mem_allCands_iff inc X e).mp (hI.1 e he)
    rw [g_mem_allCands_iff]; unfold gValidCand at hv ⊢; unfold setUniv
    have ⟨hv1, h4⟩ := Bool.and_eq_true_iff.mp hv
    have ⟨hv2, h3⟩ := Bool.and_eq_true_iff.mp hv1
    have ⟨_, h2⟩ := Bool.and_eq_true_iff.mp hv2
    simp [h2, h3, h4]
  have hAind : (loreaUnionMatroid inc).Indep A :=
    (unionIndep_iff_commonIndep inc A).mpr ⟨I, hI_univ, hAmap⟩
  have hAsub : setSub A X := by
    intro h hAh
    have ⟨e, heI, heh⟩ := g_mem_map_iff.mp ((hAmap h).mp hAh)
    subst heh
    have hv := (g_mem_allCands_iff inc X e).mp (hI.1 e heI)
    unfold gValidCand at hv
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).1).1
  have hlen : I.length = setCard A := length_eq_setCard_of_map_h hI.2.1 hAmap
  have hle_rk : I.length ≤ (loreaUnionMatroid inc).rank X := by
    rw [hlen]; exact Matroid.card_le_rank (loreaUnionMatroid inc) hAsub hAind
  have hrk_le := loreaUnion_rank_le_dual inc X p
  exact ⟨p, hple, hpiso, by omega⟩

theorem lorea_rank_le_partition {n m : Nat} (inc : Fin m → Fin n → Bool)
    (X : Fin m → Bool) (p : Fin n → Fin n) :
    (loreaMatroid inc).rank X ≤ n - numParts p + eCross1 inc X p := by
  have h := loreaUnion_rank_le_dual (r := 1) (fun _ => inc) X (fun _ => p)
  have hfr1 : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := rfl
  have hsum : sumFin 1 (fun _ => n - numParts p) = n - numParts p := by
    unfold sumFin; rw [hfr1]; simp
  have hcr : eCross (r := 1) (fun _ => inc) X (fun _ => p) = eCross1 inc X p := by
    unfold eCross eCross1 crossesAny
    apply countP_congr
    intro h _
    rw [hfr1]; simp
  rw [hsum, hcr] at h
  exact h

theorem lorea_rank_eq_min_partition {n m : Nat} (inc : Fin m → Fin n → Bool)
    (X : Fin m → Bool) :
    ∃ p : Fin n → Fin n,
      n - numParts p + eCross1 inc X p = (loreaMatroid inc).rank X := by
  have ⟨p, _, _, heq⟩ := loreaUnion_rank_eq_min_partitions (r := 1) (fun _ => inc) X
  refine ⟨p ⟨0, Nat.zero_lt_one⟩, ?_⟩
  have hfr1 : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := rfl
  have hsum : sumFin 1 (fun c => n - numParts (p c)) = n - numParts (p ⟨0, Nat.zero_lt_one⟩) := by
    unfold sumFin; rw [hfr1]; simp
  have hcr : eCross (r := 1) (fun _ => inc) X p = eCross1 inc X (p ⟨0, Nat.zero_lt_one⟩) := by
    unfold eCross eCross1 crossesAny
    apply countP_congr
    intro h _
    rw [hfr1]; simp
  rw [hsum, hcr] at heq
  exact heq

theorem lorea_rank_congr_on {n m : Nat} (inc1 inc2 : Fin m → Fin n → Bool)
    (X : Fin m → Bool) (heq : ∀ h, X h = true → inc1 h = inc2 h) :
    (loreaMatroid inc1).rank X = (loreaMatroid inc2).rank X := by
  have hcr_eq : ∀ p : Fin n → Fin n, eCross1 inc1 X p = eCross1 inc2 X p := by
    intro p
    unfold eCross1
    apply countP_congr
    intro h _
    cases hXh : X h
    · rfl
    · simp only [Bool.true_and]
      have hinc := heq h hXh
      unfold crossesPart
      rw [hinc]
  have ⟨p1, hp1⟩ := lorea_rank_eq_min_partition inc1 X
  have ⟨p2, hp2⟩ := lorea_rank_eq_min_partition inc2 X
  have hle1 : (loreaMatroid inc1).rank X ≤ (loreaMatroid inc2).rank X := by
    rw [← hp2, ← hcr_eq p2]; exact lorea_rank_le_partition inc1 X p2
  have hle2 : (loreaMatroid inc2).rank X ≤ (loreaMatroid inc1).rank X := by
    rw [← hp1, hcr_eq p1]; exact lorea_rank_le_partition inc2 X p1
  omega

private theorem countP_any_le_sumFin {m r : Nat} (q : Fin m → Bool) (f : Fin r → Fin m → Bool) :
    (List.finRange m).countP (fun h => q h && (List.finRange r).any (fun c => f c h)) ≤
    sumFin r (fun c => (List.finRange m).countP (fun h => q h && f c h)) := by
  have hlist : ∀ (l : List (Fin m)),
      l.countP (fun h => q h && (List.finRange r).any (fun c => f c h)) ≤
      sumFin r (fun c => l.countP (fun h => q h && f c h)) := by
    intro l
    induction l with
    | nil => simp [sumFin_zero]
    | cons a l ih =>
      rw [countP_cons_b2n]
      have hsplit : sumFin r (fun c => (a :: l).countP (fun h => q h && f c h)) =
          sumFin r (fun c => b2n (q a && f c a)) +
          sumFin r (fun c => l.countP (fun h => q h && f c h)) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro c; exact countP_cons_b2n _ a l
      rw [hsplit]
      have hpt : b2n (q a && (List.finRange r).any (fun c => f c a)) ≤
          sumFin r (fun c => b2n (q a && f c a)) := by
        cases hqa : q a
        · simp [b2n]
        · cases hany : (List.finRange r).any (fun c => f c a)
          · simp [b2n]
          · simp only [Bool.true_and, b2n, ↓reduceIte]
            have ⟨c0, _, hc0⟩ := (g_list_any_eq_true _ _).mp hany
            have hge1 : ∀ (cs : List (Fin r)), c0 ∈ cs →
                1 ≤ cs.foldr (fun c acc => b2n (f c a) + acc) 0 := by
              intro cs
              induction cs with
              | nil => intro h; nomatch h
              | cons c cs ihc =>
                intro hmem
                simp only [List.foldr_cons]
                cases hmem with
                | head => rw [hc0]; simp [b2n]
                | tail _ htail => have := ihc htail; omega
            have h1 := hge1 (List.finRange r) (mem_finRange c0)
            have hcongr : sumFin r (fun c => b2n (f c a)) =
                sumFin r (fun c => if f c a = true then 1 else 0) :=
              sumFin_congr (fun c => rfl)
            unfold sumFin at hcongr ⊢
            rw [← hcongr]
            exact h1
      omega
  exact hlist (List.finRange m)

theorem loreaUnion_rank_le_edmonds {N m r : Nat}
    (inc : Fin r → Fin m → Fin N → Bool) (X B : Fin m → Bool) (_hB : setSub B X) :
    (loreaUnionMatroid inc).rank X ≤
      setCard B + sumFin r (fun c => (loreaMatroid (inc c)).rank (setDiff X B)) := by
  let p (c : Fin r) : Fin N → Fin N :=
    Classical.choose (lorea_rank_eq_min_partition (inc c) (setDiff X B))
  have hp : ∀ c : Fin r,
      N - numParts (p c) + eCross1 (inc c) (setDiff X B) (p c) =
      (loreaMatroid (inc c)).rank (setDiff X B) := fun c =>
    Classical.choose_spec (lorea_rank_eq_min_partition (inc c) (setDiff X B))
  have hle := loreaUnion_rank_le_dual inc X p
  have heCross_split : eCross inc X p ≤
      setCard B + sumFin r (fun c => eCross1 (inc c) (setDiff X B) (p c)) := by
    unfold eCross
    have hdiff := countP_add_diff (fun h => X h && crossesAny inc p h) B (List.finRange m)
    have hpart1 : (List.finRange m).countP (fun h => (X h && crossesAny inc p h) && B h) ≤
        setCard B :=
      countP_le_of_imp _ B (fun _ h => (Bool.and_eq_true_iff.mp h).2) (List.finRange m)
    have hpart2 :
        (List.finRange m).countP (fun h => (X h && crossesAny inc p h) && !B h) =
        (List.finRange m).countP (fun h => setDiff X B h &&
          (List.finRange r).any (fun c => crossesPart (inc c) (p c) h)) := by
      apply countP_congr; intro h _
      unfold setDiff crossesAny
      cases X h <;> cases B h <;> cases (List.finRange r).any (fun c => crossesPart (inc c) (p c) h) <;> rfl
    have hpart2_le := countP_any_le_sumFin (setDiff X B) (fun c h => crossesPart (inc c) (p c) h)
    rw [hdiff, hpart2]
    unfold eCross1
    omega
  have hsum_eq : sumFin r (fun c => (loreaMatroid (inc c)).rank (setDiff X B)) =
      sumFin r (fun c => N - numParts (p c)) +
      sumFin r (fun c => eCross1 (inc c) (setDiff X B) (p c)) := by
    rw [← sumFin_add]
    exact sumFin_congr (fun c => (hp c).symm)
  omega

theorem loreaUnion_rank_eq_edmonds {N m r : Nat}
    (inc : Fin r → Fin m → Fin N → Bool) (X : Fin m → Bool) :
    ∃ B : Fin m → Bool, setSub B X ∧
      setCard B + sumFin r (fun c => (loreaMatroid (inc c)).rank (setDiff X B)) =
        (loreaUnionMatroid inc).rank X := by
  have ⟨p, _, _, heq⟩ := loreaUnion_rank_eq_min_partitions inc X
  let B : Fin m → Bool := fun h => X h && crossesAny inc p h
  have hBsub : setSub B X := fun h hh => (Bool.and_eq_true_iff.mp hh).1
  have hBcard : setCard B = eCross inc X p := rfl
  have hle_each : ∀ c : Fin r, (loreaMatroid (inc c)).rank (setDiff X B) ≤ N - numParts (p c) := by
    intro c
    have h1 := lorea_rank_le_partition (inc c) (setDiff X B) (p c)
    have hzero : eCross1 (inc c) (setDiff X B) (p c) = 0 := by
      unfold eCross1
      apply countP_eq_zero_of_false
      intro h
      unfold setDiff B
      cases hXh : X h
      · rfl
      · cases hcp : crossesPart (inc c) (p c) h
        · simp
        · have hca : crossesAny inc p h = true :=
            (g_list_any_eq_true _ _).mpr ⟨c, mem_finRange c, hcp⟩
          simp [hca]
    omega
  have hsum_le : sumFin r (fun c => (loreaMatroid (inc c)).rank (setDiff X B)) ≤
      sumFin r (fun c => N - numParts (p c)) := sumFin_le hle_each
  have hge := loreaUnion_rank_le_edmonds inc X B hBsub
  exact ⟨B, hBsub, by omega⟩

theorem loreaUnion_polymatroid_bound {N m r : Nat}
    (inc : Fin r → Fin m → Fin N → Bool)
    (z : Fin m → Q) (hz0 : ∀ h, (0 : Q) ≤ z h) (hz1 : ∀ h, z h ≤ (1 : Q)) :
    ∃ (y1 : Fin m → Q) (p : Fin r → Fin N → Fin N),
      InIndepPolytope (loreaUnionMatroid inc) y1 ∧
      (∀ h, y1 h ≤ z h) ∧
      (∀ c : Fin r, ∀ u : Fin N, (p c u).val ≤ u.val) ∧
      (∀ c : Fin r, ∀ v : Fin N,
        (∀ h u, inc c h u = true → inc c h v = true → u = v) → p c v = v) ∧
      Q.ofNat (sumFin r (fun c => N - numParts (p c))) +
        sumSubsetQ z (crossesAny inc p) ≤ sumFinQ m y1 := by
  have ⟨y1, A, hy1, hy1z, htot, _⟩ := polymatroid_dominance (loreaUnionMatroid inc) z hz0
  have ⟨p, hple, hpiso, hrk⟩ := loreaUnion_rank_eq_min_partitions inc A
  refine ⟨y1, p, hy1, hy1z, hple, hpiso, ?_⟩
  rw [htot, ← hrk, Q.ofNat_add, Q.add_assoc]
  apply Q.add_le_add_left
  have hsplit : sumSubsetQ z (crossesAny inc p) =
      sumSubsetQ z (fun h => A h && crossesAny inc p h) +
      sumSubsetQ z (fun h => !A h && crossesAny inc p h) := by
    unfold sumSubsetQ
    rw [← sumFinQ_add]
    apply sumFinQ_congr
    intro h
    cases hA : A h
    · cases hC : crossesAny inc p h
      · simp [hA, hC]; exact (Q.add_zero 0).symm
      · simp [hA, hC]; exact (Q.zero_add (z h)).symm
    · cases hC : crossesAny inc p h
      · simp [hA, hC]; exact (Q.add_zero 0).symm
      · simp [hA, hC]; exact (Q.add_zero (z h)).symm
  rw [hsplit]
  have h1 : sumSubsetQ z (fun h => A h && crossesAny inc p h) ≤ Q.ofNat (eCross inc A p) := by
    have hones : Q.ofNat (eCross inc A p) =
        sumSubsetQ (fun _ => (1 : Q)) (fun h => A h && crossesAny inc p h) :=
      (sumSubsetQ_ones (fun h => A h && crossesAny inc p h)).symm
    rw [hones]
    exact sumSubsetQ_mono hz1 _
  have h2 : sumSubsetQ z (fun h => !A h && crossesAny inc p h) ≤ sumSubsetQ z (setCompl A) := by
    unfold sumSubsetQ setCompl
    apply sumFinQ_le
    intro h
    cases hA : A h
    · cases hC : crossesAny inc p h
      · simp [hA, hC]; exact hz0 h
      · simp [hA, hC]; exact Q.le_refl (z h)
    · simp [hA]; exact Q.le_refl 0
  exact Q.add_le_add h1 h2

theorem loreaUnion_base_to_trees {N m r : Nat}
    (inc : Fin r → Fin m → Fin N → Bool)
    (nv : Fin r → Nat) (hnv_pos : ∀ c, 0 < nv c) (hnv_le : ∀ c, nv c ≤ N)
    (hsupp : ∀ c h v, nv c ≤ v.val → inc c h v = false)
    (hrank : (loreaUnionMatroid inc).rank setUniv = sumFin r (fun c => nv c - 1))
    {F : Fin m → Bool} (hF : (loreaUnionMatroid inc).IsBase F) :
    ∃ T : Fin r → List (Fin m × Fin N × Fin N),
      (∀ c, ∀ e ∈ T c,
        F e.1 = true ∧ inc c e.1 e.2.1 = true ∧ inc c e.1 e.2.2 = true ∧
        e.2.1 ≠ e.2.2 ∧ e.2.1.val < nv c ∧ e.2.2.val < nv c) ∧
      (∀ c, NoDup ((T c).map Prod.fst)) ∧
      (∀ c1 c2, c1 ≠ c2 → ∀ e1 ∈ T c1, ∀ e2 ∈ T c2, e1.1 ≠ e2.1) ∧
      (∀ h, F h = true ↔ ∃ c, h ∈ (T c).map Prod.fst) ∧
      (∀ c, (T c).length = nv c - 1 ∧
            TrimConnectedOn (nv c) (hnv_le c) (T c) ∧
            TrimAcyclic (T c)) := by
  have ⟨I, hI, hFmap⟩ := (unionIndep_iff_commonIndep inc F).mp hF.1
  have hIlen : I.length = sumFin r (fun c => nv c - 1) := by
    rw [length_eq_setCard_of_map_h hI.2.1 hFmap, hF.2, hrank]
  have hFc_lt : ∀ c : Fin r, ∀ e ∈ gColorFilter I c, e.u.val < nv c ∧ e.v.val < nv c := by
    intro c e he
    have ⟨heI, hec⟩ := g_mem_colorFilter_iff.mp he
    have hv := (g_mem_allCands_iff inc setUniv e).mp (hI.1 e heI)
    unfold gValidCand at hv
    have ⟨hv1, hinc_v⟩ := Bool.and_eq_true_iff.mp hv
    have ⟨_, hinc_u⟩ := Bool.and_eq_true_iff.mp hv1
    rw [hec] at hinc_u hinc_v
    constructor
    · cases Nat.lt_or_ge e.u.val (nv c) with
      | inl hlt => exact hlt
      | inr hge => rw [hsupp c e.h e.u hge] at hinc_u; cases hinc_u
    · cases Nat.lt_or_ge e.v.val (nv c) with
      | inl hlt => exact hlt
      | inr hge => rw [hsupp c e.h e.v hge] at hinc_v; cases hinc_v
  have hFc_high_root : ∀ c : Fin r, ∀ v : Fin N, nv c ≤ v.val →
      gCompRep (gColorFilter I c) v = v := by
    intro c v hv
    apply gCompRep_isolated (gColorFilter I c) v
    intro e he
    have ⟨hu, hv'⟩ := hFc_lt c e he
    exact ⟨fun heq => by rw [heq] at hu; omega, fun heq => by rw [heq] at hv'; omega⟩
  have hcount_high : ∀ c : Fin r,
      (List.finRange N).countP (fun v => decide (nv c ≤ v.val)) = N - nv c := by
    intro c
    have hsplit := countP_add_compl (fun v : Fin N => decide (v.val < nv c)) (List.finRange N)
    have hlt_cnt : (List.finRange N).countP (fun v : Fin N => decide (v.val < nv c)) = nv c := by
      have hrec : ∀ (k : Nat) (hk : k ≤ N),
          (List.finRange N).countP (fun v : Fin N => decide (v.val < k)) = k := by
        intro k
        induction k with
        | zero =>
          intro _
          exact countP_eq_zero_of_false _ (fun v => by simp) (List.finRange N)
        | succ k ih =>
          intro hk
          have hkv : k < N := by omega
          have hflip := g_countP_flip_one
            (p := fun v : Fin N => decide (v.val < k))
            (q := fun v : Fin N => decide (v.val < k + 1))
            (r := ⟨k, hkv⟩) (noDup_finRange N) (mem_finRange _)
            (by simp) (by simp)
            (fun v _ hne => by
              have hvn : v.val ≠ k := fun h => hne (Fin.ext h)
              cases Nat.lt_or_ge v.val k with
              | inl h1 => simp [h1, show v.val < k + 1 by omega]
              | inr h2 => simp [show ¬ v.val < k by omega, show ¬ v.val < k + 1 by omega])
          have hih := ih (by omega)
          omega
      exact hrec (nv c) (hnv_le c)
    have hcongr :
        (List.finRange N).countP (fun v : Fin N => !decide (v.val < nv c)) =
        (List.finRange N).countP (fun v : Fin N => decide (nv c ≤ v.val)) := by
      apply countP_congr; intro v _
      cases Nat.lt_or_ge v.val (nv c) with
      | inl h1 => simp [h1, show ¬ nv c ≤ v.val by omega]
      | inr h2 => simp [h2, show ¬ v.val < nv c by omega]
    rw [hlt_cnt, hcongr, length_finRange] at hsplit
    omega
  have hFc_roots_split : ∀ c : Fin r,
      numParts (gCompRep (gColorFilter I c)) =
        (List.finRange N).countP
          (fun v => (gCompRep (gColorFilter I c) v == v) && decide (v.val < nv c)) +
        (N - nv c) := by
    intro c
    rw [g_numParts_compRep_eq_countRoots]
    have hdiff := countP_add_diff (fun v => gCompRep (gColorFilter I c) v == v)
      (fun v => decide (v.val < nv c)) (List.finRange N)
    have hge_part :
        (List.finRange N).countP
          (fun v => (gCompRep (gColorFilter I c) v == v) && !decide (v.val < nv c)) =
        N - nv c := by
      rw [← hcount_high c]
      apply countP_congr; intro v _
      cases Nat.lt_or_ge v.val (nv c) with
      | inl h1 => simp [h1, show ¬ nv c ≤ v.val by omega]
      | inr h2 =>
        have hrt := beq_iff_eq.mpr (hFc_high_root c v h2)
        simp [h2, hrt, show ¬ v.val < nv c by omega]
    rw [hdiff, hge_part]
  have hFc_low_ge1 : ∀ c : Fin r,
      1 ≤ (List.finRange N).countP
        (fun v => (gCompRep (gColorFilter I c) v == v) && decide (v.val < nv c)) := by
    intro c
    let z0 : Fin N := ⟨0, Nat.lt_of_lt_of_le (hnv_pos c) (hnv_le c)⟩
    let rt := gCompRep (gColorFilter I c) z0
    have hrt_lt : rt.val < nv c :=
      Nat.lt_of_le_of_lt (gCompRep_le_self _ z0) (hnv_pos c)
    exact g_countP_ge_one (mem_finRange rt)
      (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (gCompRep_idemp _ z0), decide_eq_true hrt_lt⟩)
  have hFc_len_le : ∀ c : Fin r, (gColorFilter I c).length ≤ nv c - 1 := by
    intro c
    have hcnt := g_forest_numParts_add_length (gColorFilter I c) (hI.2.2 c)
    have hsp := hFc_roots_split c
    have hge1 := hFc_low_ge1 c
    have hleN := hnv_le c
    omega
  have hFc_len_eq : ∀ c : Fin r, (gColorFilter I c).length = nv c - 1 := by
    have hsum_eq : sumFin r (fun c => (gColorFilter I c).length) = sumFin r (fun c => nv c - 1) := by
      rw [g_sumFin_length_colorFilter I, hIlen]
    exact eq_of_sumFin_eq_of_le hFc_len_le hsum_eq
  have hFc_low_eq1 : ∀ c : Fin r,
      (List.finRange N).countP
        (fun v => (gCompRep (gColorFilter I c) v == v) && decide (v.val < nv c)) = 1 := by
    intro c
    have hcnt := g_forest_numParts_add_length (gColorFilter I c) (hI.2.2 c)
    have hsp := hFc_roots_split c
    have hlen := hFc_len_eq c
    have hpos := hnv_pos c
    have hleN := hnv_le c
    omega
  let T (c : Fin r) : List (Fin m × Fin N × Fin N) := (gColorFilter I c).map gToTrimEdge
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · intro c t ht
    have ⟨e, he, hte⟩ := g_mem_map_iff.mp ht
    subst hte
    have ⟨heI, hec⟩ := g_mem_colorFilter_iff.mp he
    have hv := (g_mem_allCands_iff inc setUniv e).mp (hI.1 e heI)
    unfold gValidCand at hv
    have ⟨hv1, hinc_v⟩ := Bool.and_eq_true_iff.mp hv
    have ⟨hv2, hinc_u⟩ := Bool.and_eq_true_iff.mp hv1
    have ⟨_, hlt_b⟩ := Bool.and_eq_true_iff.mp hv2
    have hlt : e.u.val < e.v.val := of_decide_eq_true hlt_b
    have ⟨hult, hvlt⟩ := hFc_lt c e he
    rw [hec] at hinc_u hinc_v
    exact ⟨(hFmap e.h).mpr (g_mem_map_iff.mpr ⟨e, heI, rfl⟩),
           hinc_u, hinc_v, fun huv => by dsimp only [gToTrimEdge] at huv; have := congrArg Fin.val huv; omega, hult, hvlt⟩
  · intro c
    dsimp only [T]; rw [List.map_map]
    exact g_nodup_filter_map GCand.h _ hI.2.1
  · intro c1 c2 hne t1 ht1 t2 ht2 heq
    have ⟨e1, he1, ht1e⟩ := g_mem_map_iff.mp ht1
    have ⟨e2, he2, ht2e⟩ := g_mem_map_iff.mp ht2
    subst ht1e; subst ht2e
    have ⟨he1I, he1c⟩ := g_mem_colorFilter_iff.mp he1
    have ⟨he2I, he2c⟩ := g_mem_colorFilter_iff.mp he2
    have he12 := g_inj_of_nodup_map hI.2.1 e1 he1I e2 he2I heq
    subst he12; exact hne (he1c.symm.trans he2c)
  · intro h
    rw [hFmap h]
    constructor
    · intro hm
      have ⟨e, heI, heh⟩ := g_mem_map_iff.mp hm
      exact ⟨e.color, g_mem_map_iff.mpr
        ⟨gToTrimEdge e, g_mem_map_iff.mpr ⟨e, g_mem_colorFilter_iff.mpr ⟨heI, rfl⟩, rfl⟩, heh⟩⟩
    · intro ⟨c, hc⟩
      have ⟨t, ht, hth⟩ := g_mem_map_iff.mp hc
      have ⟨e, he, hte⟩ := g_mem_map_iff.mp ht
      subst hte
      exact g_mem_map_iff.mpr ⟨e, (g_mem_colorFilter_iff.mp he).1, hth⟩
  · intro c
    refine ⟨by dsimp only [T]; rw [List.length_map]; exact hFc_len_eq c, ?_, ?_⟩
    · intro x y hx hy
      apply greach_to_trimReach
      apply (gCompRep_eq_iff (gColorFilter I c) x y).mp
      cases decEq (gCompRep (gColorFilter I c) x) (gCompRep (gColorFilter I c) y) with
      | isTrue heq => exact heq
      | isFalse hne =>
        exfalso
        have hrx := Nat.lt_of_le_of_lt (gCompRep_le_self (gColorFilter I c) x) hx
        have hry := Nat.lt_of_le_of_lt (gCompRep_le_self (gColorFilter I c) y) hy
        have hge2 := g_countP_ge_two
          (p := fun v => (gCompRep (gColorFilter I c) v == v) && decide (v.val < nv c))
          (noDup_finRange N)
          (mem_finRange (gCompRep (gColorFilter I c) x))
          (mem_finRange (gCompRep (gColorFilter I c) y)) hne
          (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (gCompRep_idemp _ x), decide_eq_true hrx⟩)
          (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (gCompRep_idemp _ y), decide_eq_true hry⟩)
        have h1 := hFc_low_eq1 c
        omega
    · exact gforest_to_trimAcyclic (fun e he => (g_mem_colorFilter_iff.mp he).2) (hI.2.2 c)

end Kriesell
