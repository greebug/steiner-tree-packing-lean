/-
  Kriesell/HyperPacking.lean
  Self-contained Lean 4.37.0 proof of the 2-Color Restricted Hypergraph
  Trimming Packing Theorem (Lemma 4 of reference/A_independent.md) via
  direct augmenting-path Matroid Intersection (Partition Matroid on
  hyperedge IDs ∩ Direct Sum of Two Graphic Matroids on `Fin n`).

  Toolchain / dependency design:
  - Pure Lean 4 core (`Init` only): ZERO Mathlib imports, ZERO external
    packages, ZERO `sorry`, ZERO custom axioms.
  - All public specification definitions are completely computable.
-/

import Kriesell.Pilot

namespace Kriesell

open KriesellPilot

/-! ## 1. Public Specification Definitions -/

/-- Color restriction class for each hyperedge. -/
inductive EdgeColor where
  | free
  | only1
  | only2
  deriving DecidableEq, Repr, BEq

/-- Whether a hyperedge of class `ec` may be placed in tree `c` (`false` = Tree 1, `true` = Tree 2). -/
def colorAllowed (ec : EdgeColor) (c : Bool) : Bool :=
  match ec, c with
  | .free,  _     => true
  | .only1, false => true
  | .only1, true  => false
  | .only2, false => false
  | .only2, true  => true

/-- Number of parts (distinct image values) of a vertex labeling `p : Fin n → Fin n`. -/
def numParts {n : Nat} (p : Fin n → Fin n) : Nat :=
  (List.finRange n).countP (fun c => (List.finRange n).any (fun x => p x == c))

/-- Hyperedge `h` crosses partition `p` iff two of its incident vertices receive different labels. -/
def crossesPart {n m : Nat} (inc : Fin m → Fin n → Bool) (p : Fin n → Fin n) (h : Fin m) : Bool :=
  (List.finRange n).any (fun u =>
    inc h u && (List.finRange n).any (fun v => inc h v && (p u != p v)))

/-- Indicator predicate for hyperedges counted by `phi inc cls p1 p2`. -/
def phiPred {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (p1 p2 : Fin n → Fin n) (h : Fin m) : Bool :=
  match cls h with
  | .free  => crossesPart inc p1 h || crossesPart inc p2 h
  | .only1 => crossesPart inc p1 h
  | .only2 => crossesPart inc p2 h

/-- Count of hyperedges crossing at least one of their allowed partitions `(p1, p2)`. -/
def phi {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (p1 p2 : Fin n → Fin n) : Nat :=
  (List.finRange m).countP (phiPred inc cls p1 p2)

/-- Remove all occurrences of `a` from a list. -/
def delElem {α : Type u} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then delElem a xs else x :: delElem a xs

/-- Undirected reachability in a trimmed edge list `T : List (Fin m × Fin n × Fin n)`. -/
inductive TrimReach {n m : Nat} (T : List (Fin m × Fin n × Fin n)) : Fin n → Fin n → Prop where
  | refl (x : Fin n) : TrimReach T x x
  | step {x y z : Fin n} (e : Fin m × Fin n × Fin n) (he : e ∈ T)
      (hlink : (e.2.1 = x ∧ e.2.2 = y) ∨ (e.2.1 = y ∧ e.2.2 = x))
      (rest : TrimReach T y z) : TrimReach T x z

/-- Every pair of vertices in `Fin n` is joined by a walk in `T`. -/
def TrimConnected {n m : Nat} (T : List (Fin m × Fin n × Fin n)) : Prop :=
  ∀ x y : Fin n, TrimReach T x y

/-- `T` is duplicate-free and every edge of `T` is a bridge (forest condition). -/
def TrimAcyclic {n m : Nat} (T : List (Fin m × Fin n × Fin n)) : Prop :=
  NoDup T ∧ ∀ e ∈ T, ¬ TrimReach (delElem e T) e.2.1 e.2.2

/-- Explicit undirected walk in a trimmed edge list `T` recording traversed edges. -/
inductive TrimWalk {n m : Nat} (T : List (Fin m × Fin n × Fin n)) : Fin n → Fin n → Type where
  | nil (x : Fin n) : TrimWalk T x x
  | cons {x y z : Fin n} (e : Fin m × Fin n × Fin n) (he : e ∈ T)
      (hlink : (e.2.1 = x ∧ e.2.2 = y) ∨ (e.2.1 = y ∧ e.2.2 = x))
      (rest : TrimWalk T y z) : TrimWalk T x z

/-- Sequence of trimmed edges traversed by a walk. -/
def TrimWalk.edges {n m : Nat} {T : List (Fin m × Fin n × Fin n)} {x y : Fin n} :
    TrimWalk T x y → List (Fin m × Fin n × Fin n)
  | .nil _ => []
  | .cons e _ _ rest => e :: rest.edges

/-! ## 2. Elementary Classical, `Bool`, `List`, `NoDup`, `delElem`, and `finRange` Utilities -/

private noncomputable def propBool (p : Prop) : Bool :=
  match Classical.propDecidable p with
  | .isTrue _ => true
  | .isFalse _ => false

private theorem propBool_eq_true (p : Prop) : propBool p = true ↔ p := by
  unfold propBool
  cases Classical.propDecidable p with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hc => (by cases hc), fun hp => absurd hp h⟩

private theorem propBool_eq_false (p : Prop) : propBool p = false ↔ ¬p := by
  unfold propBool
  cases Classical.propDecidable p with
  | isTrue h => exact ⟨fun hc => (by cases hc), fun hnp => absurd h hnp⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

private theorem exists_max_of_bounded {α : Type u} (P : α → Prop) (f : α → Nat) :
    ∀ B : Nat, (∃ a, P a) → (∀ a, P a → f a ≤ B) →
      ∃ a, P a ∧ ∀ b, P b → f b ≤ f a
  | 0, ⟨a0, ha0⟩, hB =>
      ⟨a0, ha0, fun b hb => by
        have h1 := hB b hb
        omega⟩
  | B + 1, h0, hB => by
      cases Classical.em (∃ a, P a ∧ f a = B + 1) with
      | inl hex =>
          have ⟨a, ha, hfa⟩ := hex
          exact ⟨a, ha, fun b hb => by
            have h1 := hB b hb
            omega⟩
      | inr hno =>
          apply exists_max_of_bounded P f B h0
          intro a ha
          have hle := hB a ha
          have hne : f a ≠ B + 1 := fun heq => hno ⟨a, ha, heq⟩
          omega

private theorem exists_min_nat_aux (P : Nat → Prop) :
    ∀ k : Nat, (∃ m, m ≤ k ∧ P m) → ∃ m, P m ∧ ∀ j, j < m → ¬ P j
  | 0, ⟨m, hm, hPm⟩ =>
      ⟨0, by
        have hm0 : m = 0 := by omega
        subst hm0; exact hPm, fun j hj => by omega⟩
  | k + 1, ⟨m, hm, hPm⟩ => by
      cases Classical.em (∃ r, r ≤ k ∧ P r) with
      | inl hex => exact exists_min_nat_aux P k hex
      | inr hno =>
          have hmk : m = k + 1 := by
            cases Nat.lt_or_ge m (k + 1) with
            | inl hlt => exact absurd ⟨m, by omega, hPm⟩ hno
            | inr hge => omega
          subst hmk
          refine ⟨k + 1, hPm, fun j hj hPj => hno ⟨j, by omega, hPj⟩⟩

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ k, P k) :
    ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  have ⟨k, hk⟩ := h
  exact exists_min_nat_aux P k ⟨k, Nat.le_refl k, hk⟩

private theorem fin_bne_iff {n : Nat} (a b : Fin n) : (a != b) = true ↔ a ≠ b := by
  unfold bne
  cases h : (a == b)
  · refine ⟨fun _ hab => ?_, fun _ => rfl⟩
    have ht : (a == b) = true := beq_iff_eq.mpr hab
    rw [ht] at h
    cases h
  · refine ⟨fun hc => (by cases hc), fun hne => absurd (beq_iff_eq.mp h) hne⟩

private theorem bool_and_eq_true (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp

private theorem bool_or_eq_true (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> simp

private theorem bool_not_eq_true (a : Bool) : (!a) = true ↔ a = false := by
  cases a <;> simp

private theorem not_mem_nil {α : Type u} (x : α) : x ∉ ([] : List α) :=
  fun h => by cases h

private theorem mem_cons_iff {α : Type u} {x a : α} {l : List α} :
    x ∈ a :: l ↔ x = a ∨ x ∈ l := by
  constructor
  · intro h
    cases h with
    | head => exact Or.inl rfl
    | tail _ hm => exact Or.inr hm
  · intro h
    cases h with
    | inl heq => subst heq; exact List.Mem.head _
    | inr hm => exact List.Mem.tail _ hm

private theorem mem_append_iff {α : Type u} {x : α} :
    ∀ {l1 l2 : List α}, x ∈ l1 ++ l2 ↔ x ∈ l1 ∨ x ∈ l2
  | [], l2 => ⟨fun h => Or.inr h, fun h => by cases h with | inl h1 => cases h1 | inr h2 => exact h2⟩
  | a :: l1, l2 => by
      have ih := mem_append_iff (x := x) (l1 := l1) (l2 := l2)
      constructor
      · intro h
        cases mem_cons_iff.mp h with
        | inl heq => exact Or.inl (mem_cons_iff.mpr (Or.inl heq))
        | inr htail =>
            cases ih.mp htail with
            | inl h1 => exact Or.inl (mem_cons_iff.mpr (Or.inr h1))
            | inr h2 => exact Or.inr h2
      · intro h
        cases h with
        | inl h1 =>
            cases mem_cons_iff.mp h1 with
            | inl heq => exact mem_cons_iff.mpr (Or.inl heq)
            | inr h1' => exact mem_cons_iff.mpr (Or.inr (ih.mpr (Or.inl h1')))
        | inr h2 => exact mem_cons_iff.mpr (Or.inr (ih.mpr (Or.inr h2)))

private theorem append_assoc_list {α : Type u} :
    ∀ (l1 l2 l3 : List α), (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3)
  | [], _, _ => rfl
  | a :: l1, l2, l3 => congrArg (a :: ·) (append_assoc_list l1 l2 l3)

private theorem append_nil_list {α : Type u} : ∀ (l : List α), l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (append_nil_list l)

private theorem nil_append_list {α : Type u} (l : List α) : [] ++ l = l := rfl

private theorem cons_append_list {α : Type u} (a : α) (l1 l2 : List α) :
    (a :: l1) ++ l2 = a :: (l1 ++ l2) := rfl

private theorem length_append_list {α : Type u} :
    ∀ (l1 l2 : List α), (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => by simp
  | _ :: l1, l2 => by
      have ih := length_append_list l1 l2
      change (l1 ++ l2).length + 1 = (l1.length + 1) + l2.length
      omega

private theorem map_append_list {α : Type u} {β : Type v} (f : α → β) :
    ∀ (l1 l2 : List α), (l1 ++ l2).map f = l1.map f ++ l2.map f
  | [], _ => rfl
  | a :: l1, l2 => congrArg (f a :: ·) (map_append_list f l1 l2)

private theorem filter_append_list {α : Type u} (p : α → Bool) :
    ∀ (l1 l2 : List α), (l1 ++ l2).filter p = l1.filter p ++ l2.filter p
  | [], _ => rfl
  | a :: l1, l2 => by
      have ih := filter_append_list p l1 l2
      cases hp : p a <;> simp [hp, ih]

private theorem mem_map_iff {α : Type u} {β : Type v} {f : α → β} {y : β} :
    ∀ {l : List α}, y ∈ l.map f ↔ ∃ x, x ∈ l ∧ f x = y
  | [] => ⟨fun h => (nomatch h), fun ⟨_, hx, _⟩ => nomatch hx⟩
  | a :: l => by
      have ih := mem_map_iff (f := f) (y := y) (l := l)
      constructor
      · intro h
        cases mem_cons_iff.mp h with
        | inl heq => exact ⟨a, List.Mem.head _, heq.symm⟩
        | inr htail =>
            have ⟨x, hx, hfx⟩ := ih.mp htail
            exact ⟨x, List.Mem.tail _ hx, hfx⟩
      · intro ⟨x, hx, hfx⟩
        cases mem_cons_iff.mp hx with
        | inl heq => subst heq; subst hfx; exact List.Mem.head _
        | inr htail => exact List.Mem.tail _ (ih.mpr ⟨x, htail, hfx⟩)

private theorem length_map_list {α : Type u} {β : Type v} (f : α → β) :
    ∀ (l : List α), (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (length_map_list f l)

private theorem map_comp_list {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β) (g : β → γ) :
    ∀ (l : List α), (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | a :: l => congrArg (g (f a) :: ·) (map_comp_list f g l)

private theorem mem_iff_append {α : Type u} {a : α} :
    ∀ {l : List α}, a ∈ l ↔ ∃ l1 l2, l = l1 ++ a :: l2
  | [] => ⟨fun h => (nomatch h), fun ⟨l1, l2, h⟩ => by cases l1 <;> cases h⟩
  | x :: xs => by
      have ih := mem_iff_append (a := a) (l := xs)
      constructor
      · intro h
        cases mem_cons_iff.mp h with
        | inl heq => subst heq; exact ⟨[], xs, rfl⟩
        | inr htail =>
            have ⟨l1, l2, hxs⟩ := ih.mp htail
            exact ⟨x :: l1, l2, congrArg (x :: ·) hxs⟩
      · intro ⟨l1, l2, h⟩
        cases l1 with
        | nil =>
            injection h with h1 _
            subst h1
            exact List.Mem.head _
        | cons y ys =>
            injection h with _ h2
            exact List.Mem.tail _ (ih.mpr ⟨ys, l2, h2⟩)

private theorem filter_eq_append {α : Type u} (p : α → Bool) :
    ∀ (l a1 a2 : List α), l.filter p = a1 ++ a2 →
      ∃ b1 b2, l = b1 ++ b2 ∧ b1.filter p = a1 ∧ b2.filter p = a2
  | [], a1, a2, h => by
      cases a1 with
      | nil =>
          cases a2 with
          | nil => exact ⟨[], [], rfl, rfl, rfl⟩
          | cons _ _ => cases h
      | cons _ _ => cases h
  | x :: xs, a1, a2, h => by
      cases hpx : p x
      · simp [hpx] at h
        have ⟨b1, b2, hxs, hb1, hb2⟩ := filter_eq_append p xs a1 a2 h
        exact ⟨x :: b1, b2, congrArg (x :: ·) hxs, by simp [hpx, hb1], hb2⟩
      · simp [hpx] at h
        cases a1 with
        | nil =>
            exact ⟨[], x :: xs, rfl, rfl, by simp [hpx, h]⟩
        | cons y ys =>
            injection h with hxy hrest
            subst hxy
            have ⟨b1, b2, hxs, hb1, hb2⟩ := filter_eq_append p xs ys a2 hrest
            exact ⟨x :: b1, b2, congrArg (x :: ·) hxs, by simp [hpx, hb1], hb2⟩

private theorem filter_eq_cons {α : Type u} (p : α → Bool) :
    ∀ (l : List α) (x : α) (rest : List α), l.filter p = x :: rest →
      ∃ b1 b2, l = b1 ++ x :: b2 ∧ b1.filter p = [] ∧ b2.filter p = rest
  | [], _, _, h => by cases h
  | a :: xs, x, rest, h => by
      cases hpa : p a
      · simp [hpa] at h
        have ⟨b1, b2, hxs, hb1, hb2⟩ := filter_eq_cons p xs x rest h
        exact ⟨a :: b1, b2, congrArg (a :: ·) hxs, by simp [hpa, hb1], hb2⟩
      · simp [hpa] at h
        have ⟨hax, hrest⟩ := h
        subst hax
        exact ⟨[], xs, rfl, rfl, hrest⟩

private theorem filter_split2 {α : Type u} (p : α → Bool) (l a1 a2 a3 : List α) (x y : α)
    (h : l.filter p = a1 ++ (x :: (a2 ++ (y :: a3)))) :
    ∃ b1 b2 b3, l = b1 ++ (x :: (b2 ++ (y :: b3))) := by
  have ⟨c1, c2, hc, _, hc2⟩ := filter_eq_append p l a1 (x :: (a2 ++ (y :: a3))) h
  have ⟨d1, d2, hd, _, hd2⟩ := filter_eq_cons p c2 x (a2 ++ (y :: a3)) hc2
  have ⟨e1, e2, he, _, he2⟩ := filter_eq_append p d2 a2 (y :: a3) hd2
  have ⟨f1, f2, hf, _, _⟩ := filter_eq_cons p e2 y a3 he2
  refine ⟨c1 ++ d1, e1 ++ f1, f2, ?_⟩
  rw [hc, hd, he, hf]
  simp only [append_assoc_list]

private def rev {α : Type u} : List α → List α
  | [] => []
  | a :: l => rev l ++ [a]

private theorem rev_append {α : Type u} :
    ∀ (l1 l2 : List α), rev (l1 ++ l2) = rev l2 ++ rev l1
  | [], l2 => by simp [rev]
  | a :: l1, l2 => by
      change rev (l1 ++ l2) ++ [a] = rev l2 ++ (rev l1 ++ [a])
      rw [rev_append l1 l2, append_assoc_list]

private theorem rev_rev {α : Type u} : ∀ (l : List α), rev (rev l) = l
  | [] => rfl
  | a :: l => by
      change rev (rev l ++ [a]) = a :: l
      rw [rev_append, rev_rev l]
      rfl

private theorem mem_rev_iff {α : Type u} {x : α} : ∀ {l : List α}, x ∈ rev l ↔ x ∈ l
  | [] => ⟨fun h => h, fun h => h⟩
  | a :: l => by
      have ih := mem_rev_iff (x := x) (l := l)
      change x ∈ rev l ++ [a] ↔ x ∈ a :: l
      constructor
      · intro h
        cases mem_append_iff.mp h with
        | inl h1 => exact List.Mem.tail _ (ih.mp h1)
        | inr h2 =>
            cases mem_cons_iff.mp h2 with
            | inl heq => subst heq; exact List.Mem.head _
            | inr hc => cases hc
      · intro h
        cases mem_cons_iff.mp h with
        | inl heq => subst heq; exact mem_append_iff.mpr (Or.inr (List.Mem.head _))
        | inr h1 => exact mem_append_iff.mpr (Or.inl (ih.mpr h1))

private theorem map_rev {α : Type u} {β : Type v} (f : α → β) :
    ∀ (l : List α), (rev l).map f = rev (l.map f)
  | [] => rfl
  | a :: l => by
      change (rev l ++ [a]).map f = rev (l.map f) ++ [f a]
      rw [map_append_list, map_rev f l]
      rfl

private def concatMap {α : Type u} {β : Type v} (f : α → List β) : List α → List β
  | [] => []
  | a :: l => f a ++ concatMap f l

private theorem mem_concatMap_iff {α : Type u} {β : Type v} {f : α → List β} {y : β} :
    ∀ {l : List α}, y ∈ concatMap f l ↔ ∃ x, x ∈ l ∧ y ∈ f x
  | [] => ⟨fun h => (nomatch h), fun ⟨_, hx, _⟩ => nomatch hx⟩
  | a :: l => by
      have ih := mem_concatMap_iff (f := f) (y := y) (l := l)
      change y ∈ f a ++ concatMap f l ↔ ∃ x, x ∈ a :: l ∧ y ∈ f x
      rw [mem_append_iff, ih]
      constructor
      · intro h
        cases h with
        | inl h1 => exact ⟨a, List.Mem.head _, h1⟩
        | inr h2 =>
            have ⟨x, hx, hy⟩ := h2
            exact ⟨x, List.Mem.tail _ hx, hy⟩
      · intro h
        have ⟨x, hx, hy⟩ := h
        cases mem_cons_iff.mp hx with
        | inl heq => subst heq; exact Or.inl hy
        | inr htail => exact Or.inr ⟨x, htail, hy⟩

private def memBool {α : Type u} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | x :: xs => if x = a then true else memBool a xs

private theorem memBool_eq_true {α : Type u} [DecidableEq α] (a : α) :
    ∀ (l : List α), memBool a l = true ↔ a ∈ l
  | [] => ⟨fun h => (nomatch h), fun h => nomatch h⟩
  | x :: xs => by
      have ih := memBool_eq_true a xs
      unfold memBool
      cases decEq x a with
      | isTrue hxa =>
          rw [ite_eq_left hxa]
          subst hxa
          exact ⟨fun _ => List.Mem.head _, fun _ => rfl⟩
      | isFalse hxa =>
          rw [ite_eq_right hxa, ih, mem_cons_iff]
          exact ⟨fun h => Or.inr h, fun h => by
            cases h with
            | inl hax => exact absurd hax.symm hxa
            | inr hm => exact hm⟩

private theorem memBool_eq_false {α : Type u} [DecidableEq α] (a : α) (l : List α) :
    memBool a l = false ↔ a ∉ l := by
  cases h : memBool a l
  · exact ⟨fun _ hm => (by
      have ht := (memBool_eq_true a l).mpr hm
      rw [ht] at h; cases h), fun _ => rfl⟩
  · exact ⟨fun hc => (nomatch hc), fun hnm => absurd ((memBool_eq_true a l).mp h) hnm⟩

private theorem delElem_cons {α : Type u} [DecidableEq α] (a x : α) (xs : List α) :
    delElem a (x :: xs) = if x = a then delElem a xs else x :: delElem a xs := rfl

private theorem mem_delElem_iff {α : Type u} [DecidableEq α] {a x : α} :
    ∀ {l : List α}, x ∈ delElem a l ↔ x ∈ l ∧ x ≠ a
  | [] => ⟨fun h => (nomatch h), fun ⟨h, _⟩ => nomatch h⟩
  | y :: ys => by
      have ih := mem_delElem_iff (a := a) (x := x) (l := ys)
      rw [delElem_cons]
      cases decEq y a with
      | isTrue hya =>
          rw [ite_eq_left hya, ih, mem_cons_iff]
          subst hya
          exact ⟨fun ⟨hm, hne⟩ => ⟨Or.inr hm, hne⟩, fun ⟨hm, hne⟩ => by
            cases hm with
            | inl heq => exact absurd heq hne
            | inr hm' => exact ⟨hm', hne⟩⟩
      | isFalse hya =>
          rw [ite_eq_right hya, mem_cons_iff, mem_cons_iff, ih]
          constructor
          · intro h
            cases h with
            | inl heq => subst heq; exact ⟨Or.inl rfl, hya⟩
            | inr h2 =>
                have ⟨hm, hne⟩ := h2
                exact ⟨Or.inr hm, hne⟩
          · intro h
            have ⟨hm, hne⟩ := h
            cases hm with
            | inl heq => exact Or.inl heq
            | inr hm' => exact Or.inr ⟨hm', hne⟩

private theorem delElem_of_not_mem {α : Type u} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∉ l → delElem a l = l
  | [], _ => rfl
  | y :: ys, h => by
      have hya : y ≠ a := fun heq => h (mem_cons_iff.mpr (Or.inl heq.symm))
      have hys : a ∉ ys := fun hm => h (mem_cons_iff.mpr (Or.inr hm))
      rw [delElem_cons, ite_eq_right hya, delElem_of_not_mem hys]

private theorem nodup_delElem {α : Type u} [DecidableEq α] {a : α} :
    ∀ {l : List α}, NoDup l → NoDup (delElem a l)
  | [], .nil => .nil
  | y :: ys, .cons hy hnd => by
      rw [delElem_cons]
      cases decEq y a with
      | isTrue hya =>
          rw [ite_eq_left hya]
          exact nodup_delElem hnd
      | isFalse hya =>
          rw [ite_eq_right hya]
          refine .cons ?_ (nodup_delElem hnd)
          intro hm
          exact hy (mem_delElem_iff.mp hm).1

private theorem length_delElem_le {α : Type u} [DecidableEq α] (a : α) :
    ∀ (l : List α), (delElem a l).length ≤ l.length
  | [] => Nat.le_refl 0
  | y :: ys => by
      have ih := length_delElem_le a ys
      rw [delElem_cons]
      cases decEq y a with
      | isTrue hya => rw [ite_eq_left hya]; change (delElem a ys).length ≤ ys.length + 1; omega
      | isFalse hya => rw [ite_eq_right hya]; change (delElem a ys).length + 1 ≤ ys.length + 1; omega

private theorem length_delElem_lt_of_mem {α : Type u} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (delElem a l).length + 1 ≤ l.length
  | [], h => nomatch h
  | y :: ys, h => by
      rw [delElem_cons]
      cases decEq y a with
      | isTrue hya =>
          rw [ite_eq_left hya]
          have hle := length_delElem_le a ys
          change (delElem a ys).length + 1 ≤ ys.length + 1
          omega
      | isFalse hya =>
          rw [ite_eq_right hya]
          have hys : a ∈ ys := by
            cases mem_cons_iff.mp h with
            | inl heq => exact absurd heq.symm hya
            | inr hm => exact hm
          have ih := length_delElem_lt_of_mem hys
          change (delElem a ys).length + 1 + 1 ≤ ys.length + 1
          omega

private theorem nodup_filter {α : Type u} (p : α → Bool) :
    ∀ {l : List α}, NoDup l → NoDup (l.filter p)
  | [], .nil => .nil
  | a :: l, .cons ha hnd => by
      cases hp : p a
      · simp [hp]
        exact nodup_filter p hnd
      · simp [hp]
        refine .cons ?_ (nodup_filter p hnd)
        intro hm
        exact ha (List.mem_filter.mp hm).1

private theorem nodup_map_of_inj {α : Type u} {β : Type v} (f : α → β) :
    ∀ {l : List α}, NoDup l →
      (∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) →
      NoDup (l.map f)
  | [], .nil, _ => .nil
  | a :: l, .cons ha hnd, hinj => by
      refine .cons ?_ (nodup_map_of_inj f hnd (fun x hx y hy hxy =>
        hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy))
      intro hm
      have ⟨x, hx, hfx⟩ := mem_map_iff.mp hm
      have hxa : x = a := hinj x (List.Mem.tail _ hx) a (List.Mem.head _) hfx
      subst hxa
      exact ha hx

private theorem nodup_of_nodup_map {α : Type u} {β : Type v} (f : α → β) :
    ∀ {l : List α}, NoDup (l.map f) → NoDup l
  | [], _ => .nil
  | a :: l, .cons hfa hnd =>
      .cons (fun ha => hfa (mem_map_iff.mpr ⟨a, ha, rfl⟩)) (nodup_of_nodup_map f hnd)

private theorem nodup_filter_map {α : Type u} {β : Type v} (f : α → β) (p : α → Bool) :
    ∀ {l : List α}, NoDup (l.map f) → NoDup ((l.filter p).map f)
  | [], _ => .nil
  | a :: l, .cons hfa hnd => by
      cases hp : p a
      · simp [hp]
        exact nodup_filter_map f p hnd
      · simp [hp]
        refine .cons ?_ (nodup_filter_map f p hnd)
        intro hm
        have ⟨x, hx, hfx⟩ := mem_map_iff.mp hm
        exact hfa (mem_map_iff.mpr ⟨x, (List.mem_filter.mp hx).1, hfx⟩)

private theorem nodup_append {α : Type u} :
    ∀ {l1 l2 : List α}, NoDup l1 → NoDup l2 → (∀ x, x ∈ l1 → x ∉ l2) → NoDup (l1 ++ l2)
  | [], _, .nil, h2, _ => h2
  | a :: l1, l2, .cons ha h1, h2, hdisj => by
      refine .cons ?_ (nodup_append h1 h2 (fun x hx => hdisj x (List.Mem.tail _ hx)))
      intro hm
      cases mem_append_iff.mp hm with
      | inl h1m => exact ha h1m
      | inr h2m => exact hdisj a (List.Mem.head _) h2m

private theorem nodup_rev {α : Type u} : ∀ {l : List α}, NoDup l → NoDup (rev l)
  | [], .nil => .nil
  | a :: l, .cons ha hnd => by
      change NoDup (rev l ++ [a])
      refine nodup_append (nodup_rev hnd) (.cons (not_mem_nil a) .nil) ?_
      intro x hx hxa
      cases mem_cons_iff.mp hxa with
      | inl heq => subst heq; exact ha (mem_rev_iff.mp hx)
      | inr hc => cases hc

private theorem inj_of_nodup_map {α : Type u} {β : Type v} {f : α → β} :
    ∀ {l : List α}, NoDup (l.map f) →
      ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b
  | [], _, _, ha, _, _, _ => nomatch ha
  | x :: xs, .cons hfx hnd, a, ha, b, hb, hfab => by
      cases mem_cons_iff.mp ha with
      | inl hax =>
          subst hax
          cases mem_cons_iff.mp hb with
          | inl hbx => exact hbx.symm
          | inr hbxs =>
              exact absurd (mem_map_iff.mpr ⟨b, hbxs, hfab.symm⟩) hfx
      | inr haxs =>
          cases mem_cons_iff.mp hb with
          | inl hbx =>
              subst hbx
              exact absurd (mem_map_iff.mpr ⟨a, haxs, hfab⟩) hfx
          | inr hbxs =>
              exact inj_of_nodup_map hnd a haxs b hbxs hfab

private theorem nodup_of_no_split_eq {α : Type u} {β : Type v} (f : α → β) :
    ∀ (l : List α),
      (∀ l1 a l2 b l3, l = l1 ++ (a :: (l2 ++ (b :: l3))) → f a ≠ f b) →
      NoDup (l.map f)
  | [], _ => .nil
  | a :: l, hno => by
      refine .cons ?_ (nodup_of_no_split_eq f l (fun l1 x l2 y l3 hl =>
        hno (a :: l1) x l2 y l3 (congrArg (a :: ·) hl)))
      intro hm
      have ⟨b, hb, hfb⟩ := mem_map_iff.mp hm
      have ⟨l2, l3, hl⟩ := mem_iff_append.mp hb
      exact hno [] a l2 b l3 (congrArg (a :: ·) hl) hfb.symm

private theorem length_le_of_nodup_subset {α : Type u} [DecidableEq α] :
    ∀ {l1 l2 : List α}, NoDup l1 → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length
  | [], _, .nil, _ => Nat.zero_le _
  | a :: l1, l2, .cons ha hnd, hsub => by
      have ha2 : a ∈ l2 := hsub a (List.Mem.head _)
      have hsub' : ∀ x, x ∈ l1 → x ∈ delElem a l2 := fun x hx =>
        mem_delElem_iff.mpr ⟨hsub x (List.Mem.tail _ hx), fun hxa => ha (hxa ▸ hx)⟩
      have ih := length_le_of_nodup_subset hnd hsub'
      have hlt := length_delElem_lt_of_mem ha2
      change l1.length + 1 ≤ l2.length
      omega

private theorem length_eq_of_nodup_equiv {α : Type u} [DecidableEq α] {l1 l2 : List α}
    (h1 : NoDup l1) (h2 : NoDup l2) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.length = l2.length := by
  have hle1 := length_le_of_nodup_subset h1 (fun x hx => (heq x).mp hx)
  have hle2 := length_le_of_nodup_subset h2 (fun x hx => (heq x).mpr hx)
  omega

private theorem countP_congr {α : Type u} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x, x ∈ l → p x = q x) → l.countP p = l.countP q
  | [], _ => rfl
  | a :: l, h => by
      rw [countP_cons_b2n, countP_cons_b2n]
      have ha := h a (List.Mem.head _)
      have ih := countP_congr (l := l) (fun x hx => h x (List.Mem.tail _ hx))
      rw [ha, ih]

private theorem countP_add_not {α : Type u} (p : α → Bool) :
    ∀ (l : List α), l.countP p + l.countP (fun x => !p x) = l.length
  | [] => rfl
  | a :: l => by
      have ih := countP_add_not p l
      rw [countP_cons_b2n, countP_cons_b2n]
      unfold b2n
      cases p a <;> simp <;> omega

private theorem countP_true {α : Type u} :
    ∀ (l : List α), l.countP (fun _ => true) = l.length
  | [] => rfl
  | a :: l => by
      have ih := countP_true l
      rw [countP_cons_b2n]
      unfold b2n
      simp [ih]
      omega

private theorem countP_ge_one {α : Type u} {p : α → Bool} {a : α} :
    ∀ {l : List α}, a ∈ l → p a = true → 1 ≤ l.countP p
  | [], h, _ => nomatch h
  | x :: l, h, hpa => by
      rw [countP_cons_b2n]
      cases mem_cons_iff.mp h with
      | inl heq =>
          subst heq
          rw [hpa]
          simp [b2n]
      | inr hm =>
          have ih := countP_ge_one hm hpa
          omega

private theorem countP_ge_two {α : Type u} {p : α → Bool} {a b : α} :
    ∀ {l : List α}, NoDup l → a ∈ l → b ∈ l → a ≠ b → p a = true → p b = true →
      2 ≤ l.countP p
  | [], _, h, _, _, _, _ => nomatch h
  | x :: l, .cons hx hnd, ha, hb, hab, hpa, hpb => by
      rw [countP_cons_b2n]
      cases mem_cons_iff.mp ha with
      | inl hax =>
          subst hax
          have hbl : b ∈ l := by
            cases mem_cons_iff.mp hb with
            | inl hba => exact absurd hba.symm hab
            | inr hm => exact hm
          have h1 := countP_ge_one hbl hpb
          rw [hpa]
          simp [b2n]
          omega
      | inr hal =>
          cases mem_cons_iff.mp hb with
          | inl hbx =>
              subst hbx
              have h1 := countP_ge_one hal hpa
              rw [hpb]
              simp [b2n]
              omega
          | inr hbl =>
              have ih := countP_ge_two hnd hal hbl hab hpa hpb
              omega

private theorem countP_flip_one {α : Type u} {p q : α → Bool} {r : α} :
    ∀ {l : List α}, NoDup l → r ∈ l → p r = false → q r = true →
      (∀ x, x ∈ l → x ≠ r → p x = q x) →
      l.countP p + 1 = l.countP q
  | [], _, h, _, _, _ => nomatch h
  | a :: l, .cons ha hnd, hr, hpr, hqr, hrest => by
      rw [countP_cons_b2n, countP_cons_b2n]
      cases mem_cons_iff.mp hr with
      | inl hra =>
          subst hra
          have hcongr : l.countP p = l.countP q :=
            countP_congr (fun x hx => hrest x (List.Mem.tail _ hx) (fun hxr => ha (hxr ▸ hx)))
          rw [hpr, hqr, hcongr]
          unfold b2n
          simp
          omega
      | inr hrl =>
          have har : a ≠ r := fun heq => ha (heq.symm ▸ hrl)
          have haeq : p a = q a := hrest a (List.Mem.head _) har
          have ih := countP_flip_one hnd hrl hpr hqr
            (fun x hx hxr => hrest x (List.Mem.tail _ hx) hxr)
          rw [haeq]
          omega

private theorem mem_finRange : ∀ (n : Nat) (x : Fin n), x ∈ List.finRange n
  | 0, x => Fin.elim0 x
  | n + 1, ⟨0, _⟩ => by
      rw [List.finRange_succ]
      exact List.Mem.head _
  | n + 1, ⟨k + 1, hk⟩ => by
      rw [List.finRange_succ]
      exact List.Mem.tail _ (mem_map_iff.mpr
        ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, mem_finRange n ⟨k, Nat.lt_of_succ_lt_succ hk⟩, rfl⟩)

private theorem nodup_finRange : ∀ (n : Nat), NoDup (List.finRange n)
  | 0 => .nil
  | n + 1 => by
      rw [List.finRange_succ]
      refine .cons ?_ (nodup_map_of_inj Fin.succ (nodup_finRange n) ?_)
      · intro hm
        have ⟨y, _, hy⟩ := mem_map_iff.mp hm
        have hval : (Fin.succ y).val = (0 : Fin (n + 1)).val := congrArg Fin.val hy
        change y.val + 1 = 0 at hval
        omega
      · intro a _ b _ hab
        have hval : (Fin.succ a).val = (Fin.succ b).val := congrArg Fin.val hab
        change a.val + 1 = b.val + 1 at hval
        exact Fin.ext (by omega)

private theorem length_finRange : ∀ (n : Nat), (List.finRange n).length = n
  | 0 => rfl
  | n + 1 => by
      rw [List.finRange_succ]
      change ((List.finRange n).map Fin.succ).length + 1 = n + 1
      rw [length_map_list, length_finRange n]

private theorem list_any_eq_true {α : Type u} (p : α → Bool) :
    ∀ l : List α, l.any p = true ↔ ∃ x, x ∈ l ∧ p x = true
  | [] => ⟨fun h => (by cases h), fun ⟨_, hx, _⟩ => nomatch hx⟩
  | a :: l => by
      have ih := list_any_eq_true p l
      cases h : p a
      · have hstep : (a :: l).any p = l.any p := by simp [h]
        rw [hstep, ih]
        constructor
        · intro ⟨x, hx, hpx⟩
          exact ⟨x, List.Mem.tail _ hx, hpx⟩
        · intro ⟨x, hx, hpx⟩
          cases mem_cons_iff.mp hx with
          | inl heq => subst heq; rw [h] at hpx; cases hpx
          | inr hm => exact ⟨x, hm, hpx⟩
      · have hstep : (a :: l).any p = true := by simp [h]
        rw [hstep]
        exact ⟨fun _ => ⟨a, List.Mem.head _, h⟩, fun _ => rfl⟩

/-! ## 3. Candidate Triples, Reachability, Bridge-Forests, and `OnPath` -/

private structure Cand (n m : Nat) where
  h : Fin m
  color : Bool
  u : Fin n
  v : Fin n
  deriving DecidableEq

private def validCand {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (c : Cand n m) : Bool :=
  colorAllowed (cls c.h) c.color && decide (c.u.val < c.v.val) && inc c.h c.u && inc c.h c.v

private def allCands {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor) :
    List (Cand n m) :=
  (concatMap (fun h =>
    concatMap (fun col =>
      concatMap (fun u =>
        (List.finRange n).map (fun v => ⟨h, col, u, v⟩))
      (List.finRange n))
    [false, true])
  (List.finRange m)).filter (validCand inc cls)

private theorem mem_allCands_iff {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (c : Cand n m) :
    c ∈ allCands inc cls ↔ validCand inc cls c = true := by
  unfold allCands
  rw [List.mem_filter]
  constructor
  · intro ⟨_, hv⟩; exact hv
  · intro hv
    refine ⟨?_, hv⟩
    rw [mem_concatMap_iff]
    refine ⟨c.h, mem_finRange m c.h, ?_⟩
    rw [mem_concatMap_iff]
    refine ⟨c.color, ?_, ?_⟩
    · cases c.color
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)
    · rw [mem_concatMap_iff]
      refine ⟨c.u, mem_finRange n c.u, ?_⟩
      rw [mem_map_iff]
      exact ⟨c.v, mem_finRange n c.v, rfl⟩

private inductive Reachable {n m : Nat} (F : List (Cand n m)) : Fin n → Fin n → Prop where
  | refl (x : Fin n) : Reachable F x x
  | step {x y z : Fin n} (e : Cand n m) (he : e ∈ F)
      (hlink : (e.u = x ∧ e.v = y) ∨ (e.u = y ∧ e.v = x))
      (rest : Reachable F y z) : Reachable F x z

private theorem reach_step_u_v {n m : Nat} {F : List (Cand n m)} {e : Cand n m} (he : e ∈ F) :
    Reachable F e.u e.v :=
  Reachable.step e he (Or.inl ⟨rfl, rfl⟩) (Reachable.refl e.v)

private theorem reach_trans {n m : Nat} {F : List (Cand n m)} {a b c : Fin n}
    (h1 : Reachable F a b) (h2 : Reachable F b c) : Reachable F a c := by
  induction h1 with
  | refl _ => exact h2
  | step e he hlink _ ih => exact Reachable.step e he hlink (ih h2)

private theorem reach_symm {n m : Nat} {F : List (Cand n m)} {a b : Fin n}
    (h : Reachable F a b) : Reachable F b a := by
  induction h with
  | refl x => exact Reachable.refl x
  | step e he hlink _ ih =>
      cases hlink with
      | inl h1 => exact reach_trans ih (Reachable.step e he (Or.inr h1) (Reachable.refl _))
      | inr h2 => exact reach_trans ih (Reachable.step e he (Or.inl h2) (Reachable.refl _))

private theorem reach_mono {n m : Nat} {F1 F2 : List (Cand n m)}
    (hsub : ∀ e, e ∈ F1 → e ∈ F2) {a b : Fin n} (h : Reachable F1 a b) :
    Reachable F2 a b := by
  induction h with
  | refl x => exact Reachable.refl x
  | step e he hlink _ ih => exact Reachable.step e (hsub e he) hlink ih

private theorem reach_replace_edge {n m : Nat} {F1 F2 : List (Cand n m)}
    (hrep : ∀ e, e ∈ F1 → Reachable F2 e.u e.v) {a b : Fin n} (h : Reachable F1 a b) :
    Reachable F2 a b := by
  induction h with
  | refl x => exact Reachable.refl x
  | step e he hlink _ ih =>
      have huv := hrep e he
      cases hlink with
      | inl h1 =>
          have ⟨hu, hv⟩ := h1
          subst hu; subst hv
          exact reach_trans huv ih
      | inr h2 =>
          have ⟨hu, hv⟩ := h2
          subst hu; subst hv
          exact reach_trans (reach_symm huv) ih

private theorem reach_nil_iff {n m : Nat} {a b : Fin n} :
    Reachable ([] : List (Cand n m)) a b ↔ a = b := by
  constructor
  · intro h
    cases h with
    | refl _ => rfl
    | step _ he _ _ => cases he
  · intro heq; subst heq; exact Reachable.refl a

private theorem reach_split_or {n m : Nat} {F : List (Cand n m)} (y : Cand n m) {a b : Fin n}
    (h : Reachable F a b) :
    Reachable (delElem y F) a b ∨
    Reachable (delElem y F) a y.u ∨
    Reachable (delElem y F) a y.v := by
  induction h with
  | refl x => exact Or.inl (Reachable.refl x)
  | step e he hlink _ ih =>
      cases decEq e y with
      | isTrue hey =>
          subst hey
          cases hlink with
          | inl h1 =>
              have ⟨hu, _⟩ := h1; subst hu
              exact Or.inr (Or.inl (Reachable.refl e.u))
          | inr h2 =>
              have ⟨_, hv⟩ := h2; subst hv
              exact Or.inr (Or.inr (Reachable.refl e.v))
      | isFalse hey =>
          have he' : e ∈ delElem y F := mem_delElem_iff.mpr ⟨he, hey⟩
          cases ih with
          | inl h1 => exact Or.inl (Reachable.step e he' hlink h1)
          | inr h2 =>
              cases h2 with
              | inl h2a => exact Or.inr (Or.inl (Reachable.step e he' hlink h2a))
              | inr h2b => exact Or.inr (Or.inr (Reachable.step e he' hlink h2b))

private theorem reach_split_edge {n m : Nat} {F : List (Cand n m)} (y : Cand n m) {a b : Fin n}
    (h : Reachable F a b) (hnot : ¬ Reachable (delElem y F) a b) :
    (Reachable (delElem y F) a y.u ∧ Reachable (delElem y F) b y.v) ∨
    (Reachable (delElem y F) a y.v ∧ Reachable (delElem y F) b y.u) := by
  have ha : Reachable (delElem y F) a y.u ∨ Reachable (delElem y F) a y.v := by
    cases reach_split_or y h with
    | inl hab => exact absurd hab hnot
    | inr h2 => exact h2
  have hb : Reachable (delElem y F) b y.u ∨ Reachable (delElem y F) b y.v := by
    cases reach_split_or y (reach_symm h) with
    | inl hba => exact absurd (reach_symm hba) hnot
    | inr h2 => exact h2
  cases ha with
  | inl hau =>
      cases hb with
      | inl hbu => exact absurd (reach_trans hau (reach_symm hbu)) hnot
      | inr hbv => exact Or.inl ⟨hau, hbv⟩
  | inr hav =>
      cases hb with
      | inl hbu => exact Or.inr ⟨hav, hbu⟩
      | inr hbv => exact absurd (reach_trans hav (reach_symm hbv)) hnot

private def IsForest {n m : Nat} (F : List (Cand n m)) : Prop :=
  NoDup F ∧ ∀ e, e ∈ F → ¬ Reachable (delElem e F) e.u e.v

private theorem isForest_nil {n m : Nat} : IsForest ([] : List (Cand n m)) :=
  ⟨.nil, fun _ h => nomatch h⟩

private theorem isForest_of_subset {n m : Nat} {F1 F2 : List (Cand n m)}
    (hnd : NoDup F1) (hsub : ∀ e, e ∈ F1 → e ∈ F2) (hfor : IsForest F2) :
    IsForest F1 := by
  refine ⟨hnd, fun e he hreach => hfor.2 e (hsub e he) ?_⟩
  exact reach_mono (fun f hf =>
    mem_delElem_iff.mpr ⟨hsub f (mem_delElem_iff.mp hf).1, (mem_delElem_iff.mp hf).2⟩) hreach

private theorem isForest_of_equiv {n m : Nat} {F1 F2 : List (Cand n m)}
    (hnd2 : NoDup F2) (heq : ∀ e, e ∈ F1 ↔ e ∈ F2) (hfor1 : IsForest F1) :
    IsForest F2 :=
  isForest_of_subset hnd2 (fun e he => (heq e).mpr he) hfor1

private theorem isForest_cons {n m : Nat} {F : List (Cand n m)} {x : Cand n m}
    (hfor : IsForest F) (hnot : ¬ Reachable F x.u x.v) :
    IsForest (x :: F) := by
  have hxnot : x ∉ F := fun hx => hnot (reach_step_u_v hx)
  refine ⟨.cons hxnot hfor.1, fun e he hreach => ?_⟩
  cases mem_cons_iff.mp he with
  | inl hex =>
      subst hex
      have hdel : delElem e (e :: F) = F := by
        rw [delElem_cons, ite_eq_left rfl, delElem_of_not_mem hxnot]
      rw [hdel] at hreach
      exact hnot hreach
  | inr heF =>
      have hex : x ≠ e := fun h => hxnot (h.symm ▸ heF)
      have hdel_eq : delElem e (x :: F) = x :: delElem e F := by
        rw [delElem_cons, ite_eq_right hex]
      rw [hdel_eq] at hreach
      have hxnot' : x ∉ delElem e F := fun hx => hxnot (mem_delElem_iff.mp hx).1
      have hdel_x : delElem x (x :: delElem e F) = delElem e F := by
        rw [delElem_cons, ite_eq_left rfl, delElem_of_not_mem hxnot']
      have hnot_e : ¬ Reachable (delElem x (x :: delElem e F)) e.u e.v := by
        rw [hdel_x]
        exact hfor.2 e heF
      have hsplit := reach_split_edge x hreach hnot_e
      rw [hdel_x] at hsplit
      have hsub : ∀ f, f ∈ delElem e F → f ∈ F := fun f hf => (mem_delElem_iff.mp hf).1
      have heuv : Reachable F e.u e.v := reach_step_u_v heF
      cases hsplit with
      | inl h1 =>
          have h1a := reach_mono hsub h1.1
          have h1b := reach_mono hsub h1.2
          exact hnot (reach_trans (reach_symm h1a) (reach_trans heuv h1b))
      | inr h2 =>
          have h2a := reach_mono hsub h2.1
          have h2b := reach_mono hsub h2.2
          exact hnot (reach_trans (reach_symm h2b) (reach_trans (reach_symm heuv) h2a))

private theorem reach_erase_two {n m : Nat} {F : List (Cand n m)}
    (hfor : IsForest F) {y1 y2 : Cand n m} (hy2 : y2 ∈ F) {u v : Fin n}
    (h1 : Reachable (delElem y1 F) u v)
    (h2 : Reachable (delElem y2 F) u v) :
    Reachable (delElem y2 (delElem y1 F)) u v := by
  cases Classical.em (Reachable (delElem y2 (delElem y1 F)) u v) with
  | inl hr => exact hr
  | inr hnr =>
      have hsplit := reach_split_edge y2 h1 hnr
      have hsub : ∀ f, f ∈ delElem y2 (delElem y1 F) → f ∈ delElem y2 F := fun f hf =>
        mem_delElem_iff.mpr ⟨(mem_delElem_iff.mp (mem_delElem_iff.mp hf).1).1,
                             (mem_delElem_iff.mp hf).2⟩
      cases hsplit with
      | inl hs =>
          have hu := reach_mono hsub hs.1
          have hv := reach_mono hsub hs.2
          exact absurd (reach_trans (reach_symm hu) (reach_trans h2 hv)) (hfor.2 y2 hy2)
      | inr hs =>
          have hu := reach_mono hsub hs.1
          have hv := reach_mono hsub hs.2
          exact absurd (reach_trans (reach_symm hv) (reach_trans (reach_symm h2) hu)) (hfor.2 y2 hy2)

private def delList {α : Type u} [DecidableEq α] : List α → List α → List α
  | [], F => F
  | d :: ds, F => delList ds (delElem d F)

private theorem mem_delList_iff {α : Type u} [DecidableEq α] :
    ∀ (D F : List α) (x : α), x ∈ delList D F ↔ x ∈ F ∧ x ∉ D
  | [], F, x => ⟨fun h => ⟨h, not_mem_nil x⟩, fun ⟨h, _⟩ => h⟩
  | d :: ds, F, x => by
      have ih := mem_delList_iff ds (delElem d F) x
      change x ∈ delList ds (delElem d F) ↔ x ∈ F ∧ x ∉ d :: ds
      rw [ih, mem_delElem_iff]
      constructor
      · intro ⟨⟨hxF, hxd⟩, hxds⟩
        refine ⟨hxF, fun hm => ?_⟩
        cases mem_cons_iff.mp hm with
        | inl heq => exact hxd heq
        | inr htail => exact hxds htail
      · intro ⟨hxF, hnot⟩
        refine ⟨⟨hxF, fun heq => hnot (mem_cons_iff.mpr (Or.inl heq))⟩,
                fun hm => hnot (mem_cons_iff.mpr (Or.inr hm))⟩

private theorem reach_delList {n m : Nat} {u v : Fin n} :
    ∀ (D F : List (Cand n m)),
      IsForest F →
      Reachable F u v →
      (∀ y, y ∈ D → y ∈ F → Reachable (delElem y F) u v) →
      Reachable (delList D F) u v
  | [], F, _, hreach, _ => hreach
  | d :: ds, F, hfor, hreach, hall => by
      change Reachable (delList ds (delElem d F)) u v
      have hfor' : IsForest (delElem d F) :=
        isForest_of_subset (nodup_delElem hfor.1) (fun f hf => (mem_delElem_iff.mp hf).1) hfor
      have hreach' : Reachable (delElem d F) u v := by
        cases Classical.em (d ∈ F) with
        | inl hdF => exact hall d (List.Mem.head _) hdF
        | inr hdF => rw [delElem_of_not_mem hdF]; exact hreach
      apply reach_delList ds (delElem d F) hfor' hreach'
      intro y hy hyF'
      have hyF : y ∈ F := (mem_delElem_iff.mp hyF').1
      have hry : Reachable (delElem y F) u v := hall y (List.Mem.tail _ hy) hyF
      exact reach_erase_two hfor hyF hreach' hry

private def OnPath {n m : Nat} (F : List (Cand n m)) (u v : Fin n) (y : Cand n m) : Prop :=
  Reachable F u v ∧ y ∈ F ∧ ¬ Reachable (delElem y F) u v

private theorem swap_forest {n m : Nat} {F : List (Cand n m)} {x y : Cand n m}
    (hfor : IsForest F) (hon : OnPath F x.u x.v y) :
    IsForest (x :: delElem y F) := by
  have hfor' : IsForest (delElem y F) :=
    isForest_of_subset (nodup_delElem hfor.1) (fun f hf => (mem_delElem_iff.mp hf).1) hfor
  exact isForest_cons hfor' hon.2.2

private theorem swap_reach_iff {n m : Nat} {F : List (Cand n m)} {x y : Cand n m}
    (hon : OnPath F x.u x.v y) (a b : Fin n) :
    Reachable (x :: delElem y F) a b ↔ Reachable F a b := by
  constructor
  · intro h
    apply reach_replace_edge _ h
    intro e he
    cases mem_cons_iff.mp he with
    | inl hex => subst hex; exact hon.1
    | inr he' => exact reach_step_u_v (mem_delElem_iff.mp he').1
  · intro h
    have hy_in_swap : Reachable (x :: delElem y F) y.u y.v := by
      have hsplit := reach_split_edge y hon.1 hon.2.2
      have hsub : ∀ f, f ∈ delElem y F → f ∈ x :: delElem y F := fun f hf => List.Mem.tail _ hf
      have hxuv : Reachable (x :: delElem y F) x.u x.v := reach_step_u_v (List.Mem.head _)
      cases hsplit with
      | inl hs =>
          exact reach_trans (reach_symm (reach_mono hsub hs.1))
            (reach_trans hxuv (reach_mono hsub hs.2))
      | inr hs =>
          exact reach_trans (reach_symm (reach_mono hsub hs.2))
            (reach_trans (reach_symm hxuv) (reach_mono hsub hs.1))
    apply reach_replace_edge _ h
    intro e he
    cases decEq e y with
    | isTrue hey => subst hey; exact hy_in_swap
    | isFalse hey =>
        exact reach_step_u_v (List.Mem.tail _ (mem_delElem_iff.mpr ⟨he, hey⟩))

private theorem swap_onPath_iff {n m : Nat} {F : List (Cand n m)} {x y : Cand n m}
    (hfor : IsForest F) (hx : x ∉ F) (hon : OnPath F x.u x.v y)
    {u v : Fin n} (huv : Reachable F u v) (hno : ¬ OnPath F u v y)
    {y' : Cand n m} (hy' : y' ∈ F) (hne : y' ≠ y) :
    OnPath (x :: delElem y F) u v y' ↔ OnPath F u v y' := by
  have hfor' : IsForest (x :: delElem y F) := swap_forest hfor hon
  have hreach_y : Reachable (delElem y F) u v := by
    cases Classical.em (Reachable (delElem y F) u v) with
    | inl hr => exact hr
    | inr hnr => exact absurd ⟨huv, hon.2.1, hnr⟩ hno
  have hxy' : x ≠ y' := fun heq => hx (heq.symm ▸ hy')
  have hdel_swap : delElem y' (x :: delElem y F) = x :: delElem y' (delElem y F) := by
    rw [delElem_cons, ite_eq_right hxy']
  have hy'_in_swap : y' ∈ x :: delElem y F :=
    List.Mem.tail _ (mem_delElem_iff.mpr ⟨hy', hne⟩)
  have huv' : Reachable (x :: delElem y F) u v := (swap_reach_iff hon u v).mpr huv
  constructor
  · intro hon'
    refine ⟨huv, hy', fun hry' => hon'.2.2 ?_⟩
    have hboth : Reachable (delElem y' (delElem y F)) u v :=
      reach_erase_two hfor hy' hreach_y hry'
    rw [hdel_swap]
    exact reach_mono (fun f hf => List.Mem.tail _ hf) hboth
  · intro hon_old
    refine ⟨huv', hy'_in_swap, fun hry'_swap => ?_⟩
    have hnot_both : ¬ Reachable (delElem y' (delElem y F)) u v := fun hboth =>
      hon_old.2.2 (reach_mono (fun f hf =>
        mem_delElem_iff.mpr ⟨(mem_delElem_iff.mp (mem_delElem_iff.mp hf).1).1,
                             (mem_delElem_iff.mp hf).2⟩) hboth)
    have hsplit := reach_split_edge y' hreach_y hnot_both
    have hsub : ∀ f, f ∈ delElem y' (delElem y F) → f ∈ delElem y' (x :: delElem y F) := by
      intro f hf
      rw [hdel_swap]
      exact List.Mem.tail _ hf
    cases hsplit with
    | inl hs =>
        have h1 := reach_mono hsub hs.1
        have h2 := reach_mono hsub hs.2
        exact hfor'.2 y' hy'_in_swap (reach_trans (reach_symm h1) (reach_trans hry'_swap h2))
    | inr hs =>
        have h1 := reach_mono hsub hs.1
        have h2 := reach_mono hsub hs.2
        exact hfor'.2 y' hy'_in_swap
          (reach_trans (reach_symm h2) (reach_trans (reach_symm hry'_swap) h1))

/-! ## 4. Component Representatives and Forest Component-Count Identity -/

private def finMin {n : Nat} (a b : Fin n) : Fin n :=
  if a.val ≤ b.val then a else b

private theorem finMin_le_left {n : Nat} (a b : Fin n) : (finMin a b).val ≤ a.val := by
  unfold finMin
  split <;> omega

private theorem finMin_le_right {n : Nat} (a b : Fin n) : (finMin a b).val ≤ b.val := by
  unfold finMin
  split <;> omega

private noncomputable def compRepFold {n m : Nat} (F : List (Cand n m)) (x : Fin n) :
    Fin n → List (Fin n) → Fin n
  | acc, [] => acc
  | acc, y :: ys =>
      let acc' := if propBool (Reachable F x y) then finMin acc y else acc
      compRepFold F x acc' ys

private noncomputable def compRep {n m : Nat} (F : List (Cand n m)) (x : Fin n) : Fin n :=
  compRepFold F x x (List.finRange n)

private theorem compRepFold_reach {n m : Nat} (F : List (Cand n m)) (x : Fin n) :
    ∀ (l : List (Fin n)) (acc : Fin n),
      Reachable F x acc → Reachable F x (compRepFold F x acc l)
  | [], acc, hacc => hacc
  | y :: ys, acc, hacc => by
      unfold compRepFold
      dsimp only
      apply compRepFold_reach F x ys
      cases h : propBool (Reachable F x y)
      · rw [ite_eq_right (by decide)]; exact hacc
      · rw [ite_eq_left rfl]
        have hxy : Reachable F x y := (propBool_eq_true _).mp h
        unfold finMin
        split
        · exact hacc
        · exact hxy

private theorem compRepFold_le_acc {n m : Nat} (F : List (Cand n m)) (x : Fin n) :
    ∀ (l : List (Fin n)) (acc : Fin n), (compRepFold F x acc l).val ≤ acc.val
  | [], acc => Nat.le_refl _
  | y :: ys, acc => by
      unfold compRepFold
      dsimp only
      have ih := compRepFold_le_acc F x ys
        (if propBool (Reachable F x y) then finMin acc y else acc)
      cases h : propBool (Reachable F x y)
      · rw [h] at ih
        rw [ite_eq_right (by decide)] at ih ⊢
        exact ih
      · rw [h] at ih
        rw [ite_eq_left rfl] at ih ⊢
        have hle := finMin_le_left acc y
        omega

private theorem compRepFold_le_mem {n m : Nat} (F : List (Cand n m)) (x : Fin n) :
    ∀ (l : List (Fin n)) (acc z : Fin n),
      z ∈ l → Reachable F x z → (compRepFold F x acc l).val ≤ z.val
  | [], _, _, hz, _ => nomatch hz
  | y :: ys, acc, z, hz, hxz => by
      unfold compRepFold
      dsimp only
      cases mem_cons_iff.mp hz with
      | inl hzy =>
          subst hzy
          have ht : propBool (Reachable F x z) = true := (propBool_eq_true _).mpr hxz
          rw [ite_eq_left ht]
          have h1 := compRepFold_le_acc F x ys (finMin acc z)
          have h2 := finMin_le_right acc z
          omega
      | inr hzys =>
          exact compRepFold_le_mem F x ys _ z hzys hxz

private theorem compRep_reach {n m : Nat} (F : List (Cand n m)) (x : Fin n) :
    Reachable F x (compRep F x) :=
  compRepFold_reach F x (List.finRange n) x (Reachable.refl x)

private theorem compRep_le {n m : Nat} (F : List (Cand n m)) (x y : Fin n)
    (h : Reachable F x y) : (compRep F x).val ≤ y.val :=
  compRepFold_le_mem F x (List.finRange n) x y (mem_finRange n y) h

private theorem compRep_eq_iff {n m : Nat} (F : List (Cand n m)) (x y : Fin n) :
    compRep F x = compRep F y ↔ Reachable F x y := by
  constructor
  · intro heq
    have hx := compRep_reach F x
    have hy := compRep_reach F y
    rw [heq] at hx
    exact reach_trans hx (reach_symm hy)
  · intro hxy
    have h1 : (compRep F x).val ≤ (compRep F y).val :=
      compRep_le F x (compRep F y) (reach_trans hxy (compRep_reach F y))
    have h2 : (compRep F y).val ≤ (compRep F x).val :=
      compRep_le F y (compRep F x) (reach_trans (reach_symm hxy) (compRep_reach F x))
    exact Fin.ext (by omega)

private theorem compRep_idemp {n m : Nat} (F : List (Cand n m)) (x : Fin n) :
    compRep F (compRep F x) = compRep F x :=
  (compRep_eq_iff F (compRep F x) x).mpr (reach_symm (compRep_reach F x))

private theorem numParts_compRep_eq_countRoots {n m : Nat} (F : List (Cand n m)) :
    numParts (compRep F) = (List.finRange n).countP (fun c => compRep F c == c) := by
  unfold numParts
  apply countP_congr
  intro c _
  cases h : (compRep F c == c)
  · cases h2 : (List.finRange n).any (fun x => compRep F x == c)
    · rfl
    · have ⟨x, _, hxc⟩ := (list_any_eq_true _ _).mp h2
      have hxeq : compRep F x = c := beq_iff_eq.mp hxc
      have hcc : compRep F c = c := by rw [← hxeq]; exact compRep_idemp F x
      have ht : (compRep F c == c) = true := beq_iff_eq.mpr hcc
      rw [ht] at h; cases h
  · have hcc : compRep F c = c := beq_iff_eq.mp h
    exact (list_any_eq_true _ _).mpr ⟨c, mem_finRange n c, beq_iff_eq.mpr hcc⟩

private theorem numParts_compRep_nil {n m : Nat} :
    numParts (compRep ([] : List (Cand n m))) = n := by
  rw [numParts_compRep_eq_countRoots]
  have hcongr :
      (List.finRange n).countP (fun c => compRep ([] : List (Cand n m)) c == c) =
      (List.finRange n).countP (fun _ => true) := by
    apply countP_congr
    intro c _
    have hc : compRep ([] : List (Cand n m)) c = c :=
      (reach_nil_iff.mp (compRep_reach [] c)).symm
    exact beq_iff_eq.mpr hc
  rw [hcongr, countP_true, length_finRange]

private theorem numParts_compRep_cons {n m : Nat} {F : List (Cand n m)} {e : Cand n m}
    (hne : ¬ Reachable F e.u e.v) :
    numParts (compRep (e :: F)) + 1 = numParts (compRep F) := by
  rw [numParts_compRep_eq_countRoots, numParts_compRep_eq_countRoots]
  let r1 : Fin n := compRep F e.u
  let r2 : Fin n := compRep F e.v
  have hr12 : r1 ≠ r2 := fun heq => hne ((compRep_eq_iff F e.u e.v).mp heq)
  have hr12_val : r1.val ≠ r2.val := fun h => hr12 (Fin.ext h)
  let rmax : Fin n := if r1.val < r2.val then r2 else r1
  let rmin : Fin n := if r1.val < r2.val then r1 else r2
  have hmin_lt_max : rmin.val < rmax.val := by
    dsimp [rmin, rmax]
    cases Nat.lt_or_ge r1.val r2.val with
    | inl hlt => rw [ite_eq_left hlt, ite_eq_left hlt]; exact hlt
    | inr hge =>
        have hnot : ¬ (r1.val < r2.val) := by omega
        rw [ite_eq_right hnot, ite_eq_right hnot]; omega
  have hrmax_root : compRep F rmax = rmax := by
    dsimp [rmax, r1, r2]
    split
    · exact compRep_idemp F e.v
    · exact compRep_idemp F e.u
  have he_ef : Reachable (e :: F) e.u e.v := reach_step_u_v (List.Mem.head _)
  have hsub : ∀ f, f ∈ F → f ∈ e :: F := fun f hf => List.Mem.tail _ hf
  have hr12_ef : Reachable (e :: F) r1 r2 :=
    reach_trans (reach_symm (reach_mono hsub (compRep_reach F e.u)))
      (reach_trans he_ef (reach_mono hsub (compRep_reach F e.v)))
  have hrmax_to_rmin : Reachable (e :: F) rmax rmin := by
    dsimp [rmax, rmin]
    cases Nat.lt_or_ge r1.val r2.val with
    | inl hlt => rw [ite_eq_left hlt, ite_eq_left hlt]; exact reach_symm hr12_ef
    | inr hge =>
        have hnot : ¬ (r1.val < r2.val) := by omega
        rw [ite_eq_right hnot, ite_eq_right hnot]; exact hr12_ef
  have hrmax_false : (compRep (e :: F) rmax == rmax) = false := by
    cases h : (compRep (e :: F) rmax == rmax)
    · rfl
    · have heq := beq_iff_eq.mp h
      have hle := compRep_le (e :: F) rmax rmin hrmax_to_rmin
      rw [heq] at hle
      omega
  have hrmax_true : (compRep F rmax == rmax) = true := beq_iff_eq.mpr hrmax_root
  have henotF : e ∉ F := fun hm => hne (reach_step_u_v hm)
  have hdel_e : delElem e (e :: F) = F := by
    rw [delElem_cons, ite_eq_left rfl, delElem_of_not_mem henotF]
  apply countP_flip_one
    (p := fun c => compRep (e :: F) c == c) (q := fun c => compRep F c == c)
    (nodup_finRange n) (mem_finRange n rmax) hrmax_false hrmax_true
  intro c _ hcrmax
  cases hF : (compRep F c == c)
  · have hFne : compRep F c ≠ c := fun heq => by
      have ht := beq_iff_eq.mpr heq; rw [ht] at hF; cases hF
    have hFle : (compRep F c).val ≤ c.val := compRep_le F c c (Reachable.refl c)
    have hFne_val : (compRep F c).val ≠ c.val := fun h => hFne (Fin.ext h)
    have hEFle : (compRep (e :: F) c).val ≤ (compRep F c).val :=
      compRep_le (e :: F) c (compRep F c) (reach_mono hsub (compRep_reach F c))
    cases hEF : (compRep (e :: F) c == c)
    · rfl
    · have heq := beq_iff_eq.mp hEF
      rw [heq] at hEFle
      omega
  · have hFeq : compRep F c = c := beq_iff_eq.mp hF
    cases hEF : (compRep (e :: F) c == c)
    · exfalso
      have hEFne : compRep (e :: F) c ≠ c := fun heq => by
        have ht := beq_iff_eq.mpr heq; rw [ht] at hEF; cases hEF
      have hEFle : (compRep (e :: F) c).val ≤ c.val := compRep_le (e :: F) c c (Reachable.refl c)
      have hEFne_val : (compRep (e :: F) c).val ≠ c.val := fun h => hEFne (Fin.ext h)
      let z := compRep (e :: F) c
      have hz_lt : z.val < c.val := by omega
      have hcz_ef : Reachable (e :: F) c z := compRep_reach (e :: F) c
      have hcz_notF : ¬ Reachable (delElem e (e :: F)) c z := by
        rw [hdel_e]
        intro hczF
        have hle := compRep_le F c z hczF
        rw [hFeq] at hle
        omega
      have hsplit := reach_split_edge e hcz_ef hcz_notF
      rw [hdel_e] at hsplit
      cases hsplit with
      | inl hs =>
          have hcr1 : c = r1 := by
            rw [← hFeq]
            exact (compRep_eq_iff F c e.u).mpr hs.1
          have hr1_lt_r2 : r1.val < r2.val := by
            cases Nat.lt_or_ge r1.val r2.val with
            | inl hlt => exact hlt
            | inr hge =>
                have hnotlt : ¬ (r1.val < r2.val) := by omega
                have hrmax_eq : rmax = r1 := by dsimp [rmax]; rw [ite_eq_right hnotlt]
                exact absurd (hcr1.trans hrmax_eq.symm) hcrmax
          have hr2_le_z : r2.val ≤ z.val := compRep_le F e.v z (reach_symm hs.2)
          rw [hcr1] at hz_lt
          omega
      | inr hs =>
          have hcr2 : c = r2 := by
            rw [← hFeq]
            exact (compRep_eq_iff F c e.v).mpr hs.1
          have hr2_lt_r1 : r2.val < r1.val := by
            cases Nat.lt_or_ge r1.val r2.val with
            | inl hlt =>
                have hrmax_eq : rmax = r2 := by dsimp [rmax]; rw [ite_eq_left hlt]
                exact absurd (hcr2.trans hrmax_eq.symm) hcrmax
            | inr hge => omega
          have hr1_le_z : r1.val ≤ z.val := compRep_le F e.u z (reach_symm hs.2)
          rw [hcr2] at hz_lt
          omega
    · rfl

private theorem forest_numParts_add_length {n m : Nat} :
    ∀ (F : List (Cand n m)), IsForest F → numParts (compRep F) + F.length = n
  | [], _ => by
      change numParts (compRep []) + 0 = n
      rw [numParts_compRep_nil]
      omega
  | e :: F, hfor => by
      have henot : e ∉ F := by
        cases hfor.1 with
        | cons ha _ => exact ha
      have hndF : NoDup F := by
        cases hfor.1 with
        | cons _ hnd => exact hnd
      have hdel : delElem e (e :: F) = F := by
        rw [delElem_cons, ite_eq_left rfl, delElem_of_not_mem henot]
      have hne : ¬ Reachable F e.u e.v := by
        have h := hfor.2 e (List.Mem.head _)
        rw [hdel] at h
        exact h
      have hforF : IsForest F :=
        isForest_of_subset hndF (fun f hf => List.Mem.tail _ hf) hfor
      have ih := forest_numParts_add_length F hforF
      have hstep := numParts_compRep_cons hne
      change numParts (compRep (e :: F)) + (F.length + 1) = n
      omega

private theorem numParts_compRep_pos {n m : Nat} (hn : 0 < n) (F : List (Cand n m)) :
    1 ≤ numParts (compRep F) := by
  rw [numParts_compRep_eq_countRoots]
  let r := compRep F ⟨0, hn⟩
  exact countP_ge_one (mem_finRange n r) (beq_iff_eq.mpr (compRep_idemp F ⟨0, hn⟩))

private theorem forest_length_lt {n m : Nat} (hn : 0 < n) (F : List (Cand n m))
    (hfor : IsForest F) : F.length + 1 ≤ n := by
  have h1 := forest_numParts_add_length F hfor
  have h2 := numParts_compRep_pos hn F
  omega

private theorem reachable_of_numParts_eq_one {n m : Nat} (F : List (Cand n m))
    (h1 : numParts (compRep F) = 1) (x y : Fin n) : Reachable F x y := by
  rw [numParts_compRep_eq_countRoots] at h1
  apply (compRep_eq_iff F x y).mp
  cases decEq (compRep F x) (compRep F y) with
  | isTrue heq => exact heq
  | isFalse hne =>
      have h2 := countP_ge_two (p := fun c => compRep F c == c) (nodup_finRange n)
        (mem_finRange n (compRep F x)) (mem_finRange n (compRep F y)) hne
        (beq_iff_eq.mpr (compRep_idemp F x)) (beq_iff_eq.mpr (compRep_idemp F y))
      omega

/-! ## 5. Chordless Reverse-Order Swap Induction -/

private inductive Chordless {n m : Nat} (F : List (Cand n m)) :
    List (Cand n m × Cand n m) → Prop where
  | nil : Chordless F []
  | cons {p : Cand n m × Cand n m} {rest : List (Cand n m × Cand n m)}
      (hx : p.1 ∉ F)
      (hy : p.2 ∈ F)
      (hon : OnPath F p.1.u p.1.v p.2)
      (hx_disj : ∀ q, q ∈ rest → q.1 ≠ p.1)
      (hy_disj : ∀ q, q ∈ rest → q.2 ≠ p.2)
      (hno_chord : ∀ q, q ∈ rest → ¬ OnPath F q.1.u q.1.v p.2)
      (hrest : Chordless F rest) :
      Chordless F (p :: rest)

private theorem chordless_mem {n m : Nat} {F : List (Cand n m)} {qs : List (Cand n m × Cand n m)}
    (hc : Chordless F qs) :
    ∀ q, q ∈ qs → q.1 ∉ F ∧ q.2 ∈ F ∧ OnPath F q.1.u q.1.v q.2 := by
  induction hc with
  | nil => intro q hq; cases hq
  | cons hx hy hon _ _ _ _ ih =>
      intro q hq
      cases mem_cons_iff.mp hq with
      | inl heq => subst heq; exact ⟨hx, hy, hon⟩
      | inr htail => exact ih q htail

private def applySwaps {n m : Nat} :
    List (Cand n m) → List (Cand n m × Cand n m) → List (Cand n m)
  | F, [] => F
  | F, p :: rest => applySwaps (p.1 :: delElem p.2 F) rest

private theorem chordless_after_one_swap {n m : Nat} {F : List (Cand n m)}
    (hfor : IsForest F) {x y : Cand n m} (hx : x ∉ F) (hon : OnPath F x.u x.v y) :
    ∀ {rest : List (Cand n m × Cand n m)},
      Chordless F rest →
      (∀ q, q ∈ rest → q.1 ≠ x) →
      (∀ q, q ∈ rest → q.2 ≠ y) →
      (∀ q, q ∈ rest → ¬ OnPath F q.1.u q.1.v y) →
      Chordless (x :: delElem y F) rest
  | [], .nil, _, _, _ => .nil
  | p :: rest', .cons hpx hpy hpon hxd hyd hnc hrest', hqx, hqy, hqnc => by
      have hp1x : p.1 ≠ x := hqx p (List.Mem.head _)
      have hp2y : p.2 ≠ y := hqy p (List.Mem.head _)
      have hpnc : ¬ OnPath F p.1.u p.1.v y := hqnc p (List.Mem.head _)
      refine .cons ?_ ?_ ?_ hxd hyd ?_ ?_
      · intro hm
        cases mem_cons_iff.mp hm with
        | inl heq => exact hp1x heq
        | inr htail => exact hpx (mem_delElem_iff.mp htail).1
      · exact List.Mem.tail _ (mem_delElem_iff.mpr ⟨hpy, hp2y⟩)
      · exact (swap_onPath_iff hfor hx hon hpon.1 hpnc hpy hp2y).mpr hpon
      · intro q hq hqon'
        have hqmem := chordless_mem hrest' q hq
        have hqnc_y : ¬ OnPath F q.1.u q.1.v y := hqnc q (List.Mem.tail _ hq)
        have hqon := (swap_onPath_iff hfor hx hon hqmem.2.2.1 hqnc_y hpy hp2y).mp hqon'
        exact hnc q hq hqon
      · exact chordless_after_one_swap hfor hx hon hrest'
          (fun q hq => hqx q (List.Mem.tail _ hq))
          (fun q hq => hqy q (List.Mem.tail _ hq))
          (fun q hq => hqnc q (List.Mem.tail _ hq))

private theorem chordless_swaps_forest {n m : Nat} :
    ∀ {qs : List (Cand n m × Cand n m)} {F : List (Cand n m)},
      IsForest F → Chordless F qs →
      IsForest (applySwaps F qs) ∧
      (∀ a b : Fin n, Reachable (applySwaps F qs) a b ↔ Reachable F a b) ∧
      (∀ e, e ∈ applySwaps F qs ↔ e ∈ qs.map Prod.fst ∨ (e ∈ F ∧ e ∉ qs.map Prod.snd))
  | [], F, hfor, .nil =>
      ⟨hfor, fun _ _ => ⟨fun h => h, fun h => h⟩,
       fun e => ⟨fun h => Or.inr ⟨h, not_mem_nil e⟩, fun h => by
         cases h with | inl h1 => cases h1 | inr h2 => exact h2.1⟩⟩
  | p :: rest, F, hfor, .cons hx hy hon hxd hyd hnc hrest => by
      let F' := p.1 :: delElem p.2 F
      have hfor' : IsForest F' := swap_forest hfor hon
      have hchord' : Chordless F' rest :=
        chordless_after_one_swap hfor hx hon hrest hxd hyd hnc
      have ⟨ih_for, ih_reach, ih_mem⟩ := chordless_swaps_forest hfor' hchord'
      refine ⟨ih_for, ?_, ?_⟩
      · intro a b
        exact ⟨fun h => (swap_reach_iff hon a b).mp ((ih_reach a b).mp h),
               fun h => (ih_reach a b).mpr ((swap_reach_iff hon a b).mpr h)⟩
      · intro e
        change e ∈ applySwaps F' rest ↔
          e ∈ p.1 :: rest.map Prod.fst ∨ (e ∈ F ∧ e ∉ p.2 :: rest.map Prod.snd)
        rw [ih_mem e]
        have hp1_not_snd : p.1 ∉ rest.map Prod.snd := by
          intro hm
          have ⟨q, hq, hqp⟩ := mem_map_iff.mp hm
          have hqF := (chordless_mem hrest q hq).2.1
          exact hx (hqp ▸ hqF)
        constructor
        · intro h
          cases h with
          | inl h1 => exact Or.inl (List.Mem.tail _ h1)
          | inr h2 =>
              have ⟨heF', henot⟩ := h2
              cases mem_cons_iff.mp heF' with
              | inl heq => exact Or.inl (mem_cons_iff.mpr (Or.inl heq))
              | inr hdel =>
                  have ⟨heF, hene⟩ := mem_delElem_iff.mp hdel
                  refine Or.inr ⟨heF, fun hm => ?_⟩
                  cases mem_cons_iff.mp hm with
                  | inl h2a => exact hene h2a
                  | inr h2b => exact henot h2b
        · intro h
          cases h with
          | inl h1 =>
              cases mem_cons_iff.mp h1 with
              | inl heq =>
                  subst heq
                  exact Or.inr ⟨List.Mem.head _, hp1_not_snd⟩
              | inr htail => exact Or.inl htail
          | inr h2 =>
              have ⟨heF, henot⟩ := h2
              have hene : e ≠ p.2 := fun h2a => henot (mem_cons_iff.mpr (Or.inl h2a))
              have henot' : e ∉ rest.map Prod.snd := fun h2b => henot (mem_cons_iff.mpr (Or.inr h2b))
              exact Or.inr ⟨List.Mem.tail _ (mem_delElem_iff.mpr ⟨heF, hene⟩), henot'⟩

private theorem chordless_of_rev_split {n m : Nat} (F : List (Cand n m)) :
    ∀ (qs : List (Cand n m × Cand n m)),
      (∀ q, q ∈ qs → q.1 ∉ F ∧ q.2 ∈ F ∧ OnPath F q.1.u q.1.v q.2) →
      NoDup (qs.map Prod.fst) →
      NoDup (qs.map Prod.snd) →
      (∀ l1 p2 l2 p1 l3, qs = l1 ++ (p2 :: (l2 ++ (p1 :: l3))) → ¬ OnPath F p1.1.u p1.1.v p2.2) →
      Chordless F qs
  | [], _, _, _, _ => .nil
  | p :: rest, hall, .cons hfst hnd1, .cons hsnd hnd2, hsplit => by
      have hp := hall p (List.Mem.head _)
      refine .cons hp.1 hp.2.1 hp.2.2 ?_ ?_ ?_ ?_
      · intro q hq hqp
        exact hfst (mem_map_iff.mpr ⟨q, hq, hqp⟩)
      · intro q hq hqp
        exact hsnd (mem_map_iff.mpr ⟨q, hq, hqp⟩)
      · intro q hq
        have ⟨l2, l3, hrest⟩ := mem_iff_append.mp hq
        exact hsplit [] p l2 q l3 (congrArg (p :: ·) hrest)
      · exact chordless_of_rev_split F rest
          (fun q hq => hall q (List.Mem.tail _ hq))
          hnd1 hnd2
          (fun l1 p2 l2 p1 l3 h => hsplit (p :: l1) p2 l2 p1 l3 (congrArg (p :: ·) h))

/-! ## 6. Common Independent Sets & Matroid Intersection Dichotomy -/

private def colorFilter {n m : Nat} (I : List (Cand n m)) (c : Bool) : List (Cand n m) :=
  I.filter (fun e => e.color == c)

private theorem mem_colorFilter_iff {n m : Nat} {I : List (Cand n m)} {c : Bool} {e : Cand n m} :
    e ∈ colorFilter I c ↔ e ∈ I ∧ e.color = c := by
  unfold colorFilter
  rw [List.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, beq_iff_eq.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, beq_iff_eq.mpr h2⟩⟩

private theorem length_colorFilter_add {n m : Nat} (I : List (Cand n m)) :
    (colorFilter I false).length + (colorFilter I true).length = I.length := by
  unfold colorFilter
  rw [length_filter_eq_countP, length_filter_eq_countP]
  have hcongr :
      I.countP (fun e => e.color == true) = I.countP (fun e => !(e.color == false)) := by
    apply countP_congr
    intro e _
    cases e.color <;> rfl
  rw [hcongr]
  exact countP_add_not (fun e => e.color == false) I

private def IsCommonIndep {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (I : List (Cand n m)) : Prop :=
  (∀ e, e ∈ I → e ∈ allCands inc cls) ∧
  NoDup (I.map (·.h)) ∧
  IsForest (colorFilter I false) ∧
  IsForest (colorFilter I true)

private theorem isCommonIndep_nil {n m : Nat} (inc : Fin m → Fin n → Bool)
    (cls : Fin m → EdgeColor) : IsCommonIndep inc cls [] :=
  ⟨fun _ h => (nomatch h), NoDup.nil, isForest_nil, isForest_nil⟩

private theorem isCommonIndep_length_le {n m : Nat} (inc : Fin m → Fin n → Bool)
    (cls : Fin m → EdgeColor) (I : List (Cand n m)) (hI : IsCommonIndep inc cls I) :
    I.length ≤ m := by
  have hle : (I.map (·.h)).length ≤ (List.finRange m).length :=
    length_le_of_nodup_subset hI.2.1 (fun h _ => mem_finRange m h)
  rw [length_map_list, length_finRange] at hle
  exact hle

private theorem isCommonIndep_forest_color {n m : Nat} {inc : Fin m → Fin n → Bool}
    {cls : Fin m → EdgeColor} {I : List (Cand n m)} (hI : IsCommonIndep inc cls I) (c : Bool) :
    IsForest (colorFilter I c) := by
  cases c
  · exact hI.2.2.1
  · exact hI.2.2.2

private theorem exists_max_commonIndep {n m : Nat} (inc : Fin m → Fin n → Bool)
    (cls : Fin m → EdgeColor) :
    ∃ I : List (Cand n m), IsCommonIndep inc cls I ∧
      ∀ I', IsCommonIndep inc cls I' → I'.length ≤ I.length :=
  exists_max_of_bounded (IsCommonIndep inc cls) List.length m
    ⟨[], isCommonIndep_nil inc cls⟩
    (fun I hI => isCommonIndep_length_le inc cls I hI)

private def X1 {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (I : List (Cand n m)) (x : Cand n m) : Prop :=
  x ∈ allCands inc cls ∧ x ∉ I ∧ ∀ y, y ∈ I → y.h ≠ x.h

private def X2 {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (I : List (Cand n m)) (x : Cand n m) : Prop :=
  x ∈ allCands inc cls ∧ x ∉ I ∧ ¬ Reachable (colorFilter I x.color) x.u x.v

private def EdgeR {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (I : List (Cand n m)) (x y : Cand n m) : Prop :=
  x ∈ allCands inc cls ∧ x ∉ I ∧ y ∈ I ∧ x.color = y.color ∧
  OnPath (colorFilter I x.color) x.u x.v y

private def EdgeL {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (I : List (Cand n m)) (y x : Cand n m) : Prop :=
  y ∈ I ∧ x ∈ allCands inc cls ∧ x ∉ I ∧ y.h = x.h

private inductive ValidChain {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (I : List (Cand n m)) :
    Cand n m → List (Cand n m × Cand n m) → Cand n m → Prop where
  | nil {x z : Cand n m} (hxz : x = z) (hin : x ∈ allCands inc cls) (hout : x ∉ I) :
      ValidChain inc cls I x [] z
  | cons {x x' z : Cand n m} {p : Cand n m × Cand n m} {rest : List (Cand n m × Cand n m)}
      (hxeq : p.1 = x)
      (hR : EdgeR inc cls I p.1 p.2)
      (hL : EdgeL inc cls I p.2 x')
      (hrest : ValidChain inc cls I x' rest z) :
      ValidChain inc cls I x (p :: rest) z

private theorem validChain_start_out {n m : Nat} {inc : Fin m → Fin n → Bool}
    {cls : Fin m → EdgeColor} {I : List (Cand n m)} {x0 xe : Cand n m}
    {ps : List (Cand n m × Cand n m)} (hc : ValidChain inc cls I x0 ps xe) :
    x0 ∈ allCands inc cls ∧ x0 ∉ I := by
  cases hc with
  | nil _ hin hout => exact ⟨hin, hout⟩
  | cons hxeq hR _ _ => rw [← hxeq]; exact ⟨hR.1, hR.2.1⟩

private theorem validChain_end_out {n m : Nat} {inc : Fin m → Fin n → Bool}
    {cls : Fin m → EdgeColor} {I : List (Cand n m)} {x0 xe : Cand n m}
    {ps : List (Cand n m × Cand n m)} (hc : ValidChain inc cls I x0 ps xe) :
    xe ∈ allCands inc cls ∧ xe ∉ I := by
  induction hc with
  | nil hxz hin hout => subst hxz; exact ⟨hin, hout⟩
  | cons _ _ _ _ ih => exact ih

private theorem validChain_mem_edgeR {n m : Nat} {inc : Fin m → Fin n → Bool}
    {cls : Fin m → EdgeColor} {I : List (Cand n m)} {x0 xe : Cand n m}
    {ps : List (Cand n m × Cand n m)} (hc : ValidChain inc cls I x0 ps xe) :
    ∀ p, p ∈ ps → EdgeR inc cls I p.1 p.2 := by
  induction hc with
  | nil _ _ _ => intro _ h; cases h
  | cons _ hR _ _ ih =>
      intro q hq
      cases mem_cons_iff.mp hq with
      | inl heq => subst heq; exact hR
      | inr htail => exact ih q htail

private theorem validChain_append {n m : Nat} {inc : Fin m → Fin n → Bool}
    {cls : Fin m → EdgeColor} {I : List (Cand n m)} {x0 xm xe : Cand n m}
    {l1 l2 : List (Cand n m × Cand n m)}
    (h1 : ValidChain inc cls I x0 l1 xm) (h2 : ValidChain inc cls I xm l2 xe) :
    ValidChain inc cls I x0 (l1 ++ l2) xe := by
  induction h1 with
  | nil hxz _ _ => subst hxz; exact h2
  | cons hxeq hR hL _ ih => exact ValidChain.cons hxeq hR hL (ih h2)

private theorem validChain_split {n m : Nat} {inc : Fin m → Fin n → Bool}
    {cls : Fin m → EdgeColor} {I : List (Cand n m)} :
    ∀ (l1 l2 : List (Cand n m × Cand n m)) (x0 xe : Cand n m),
      ValidChain inc cls I x0 (l1 ++ l2) xe →
      ∃ xm, ValidChain inc cls I x0 l1 xm ∧ ValidChain inc cls I xm l2 xe
  | [], l2, x0, xe, h =>
      let ⟨hin, hout⟩ := validChain_start_out h
      ⟨x0, ValidChain.nil rfl hin hout, h⟩
  | p :: l1, l2, x0, xe, h => by
      cases h with
      | cons hxeq hR hL hrest =>
          have ⟨xm, h1, h2⟩ := validChain_split l1 l2 _ xe hrest
          exact ⟨xm, ValidChain.cons hxeq hR hL h1, h2⟩

private theorem validChain_xs_map_h {n m : Nat} {inc : Fin m → Fin n → Bool}
    {cls : Fin m → EdgeColor} {I : List (Cand n m)} {x0 xe : Cand n m}
    {ps : List (Cand n m × Cand n m)} (hc : ValidChain inc cls I x0 ps xe) :
    (ps.map Prod.fst ++ [xe]).map (·.h) = x0.h :: (ps.map Prod.snd).map (·.h) := by
  induction hc with
  | nil hxz _ _ => subst hxz; rfl
  | cons hxeq _ hL _ ih =>
      rw [List.map_cons, cons_append_list, List.map_cons, List.map_cons, List.map_cons,
          hxeq, ih, hL.2.2.2]

/-! ### Case 1: Existence of an Augmenting Chain Contradicts Maximality of `I` -/

private theorem augment_contradiction {n m : Nat} {inc : Fin m → Fin n → Bool}
    {cls : Fin m → EdgeColor} {I : List (Cand n m)}
    (hI : IsCommonIndep inc cls I)
    (hmax : ∀ I', IsCommonIndep inc cls I' → I'.length ≤ I.length)
    (hex : ∃ x0 ps xe, X1 inc cls I x0 ∧ X2 inc cls I xe ∧ ValidChain inc cls I x0 ps xe) :
    False := by
  have ⟨kmin, ⟨x0, ps, xe, hlen, hX1, hX2, hchain⟩, hmin⟩ :=
    exists_min_nat
      (fun k => ∃ x0 ps xe, ps.length = k ∧ X1 inc cls I x0 ∧ X2 inc cls I xe ∧
        ValidChain inc cls I x0 ps xe)
      (by
        have ⟨x0, ps, xe, h1, h2, h3⟩ := hex
        exact ⟨ps.length, x0, ps, xe, rfl, h1, h2, h3⟩)
  -- Shortcut elimination: no forward EdgeR shortcut across `ps`.
  have hno_shortcut :
      ∀ l1 p1 l2 p2 l3, ps = l1 ++ (p1 :: (l2 ++ (p2 :: l3))) → ¬ EdgeR inc cls I p1.1 p2.2 := by
    intro l1 p1 l2 p2 l3 hps hEdge
    have hc12 : ValidChain inc cls I x0 (l1 ++ (p1 :: (l2 ++ (p2 :: l3)))) xe := by
      rw [← hps]; exact hchain
    have ⟨xm1, hc_pref, hc_tail1⟩ := validChain_split l1 (p1 :: (l2 ++ (p2 :: l3))) x0 xe hc12
    have hxm1 : p1.1 = xm1 := by
      cases hc_tail1 with
      | cons hxeq _ _ _ => exact hxeq
    have hc23 : ValidChain inc cls I x0 ((l1 ++ p1 :: l2) ++ (p2 :: l3)) xe := by
      rw [append_assoc_list, cons_append_list]
      exact hc12
    have ⟨xm2, _, hc_tail2⟩ := validChain_split (l1 ++ p1 :: l2) (p2 :: l3) x0 xe hc23
    cases hc_tail2 with
    | cons _ _ hL2 hc_suff =>
        have hshort : ValidChain inc cls I x0 (l1 ++ (p1.1, p2.2) :: l3) xe :=
          validChain_append hc_pref (ValidChain.cons hxm1 hEdge hL2 hc_suff)
        have hlen_lt : (l1 ++ (p1.1, p2.2) :: l3).length < kmin := by
          rw [← hlen, hps]
          simp only [length_append_list, List.length_cons]
          omega
        exact hmin _ hlen_lt ⟨x0, l1 ++ (p1.1, p2.2) :: l3, xe, rfl, hX1, hX2, hshort⟩
  let xs : List (Cand n m) := ps.map Prod.fst ++ [xe]
  let ys : List (Cand n m) := ps.map Prod.snd
  have hnd_ys : NoDup ys := by
    apply nodup_of_no_split_eq Prod.snd ps
    intro l1 p1 l2 p2 l3 hps heq
    have hp1R : EdgeR inc cls I p1.1 p1.2 :=
      validChain_mem_edgeR hchain p1 (hps.symm ▸ mem_append_iff.mpr (Or.inr (List.Mem.head _)))
    rw [heq] at hp1R
    exact hno_shortcut l1 p1 l2 p2 l3 hps hp1R
  have hys_sub_I : ∀ y, y ∈ ys → y ∈ I := by
    intro y hy
    have ⟨p, hp, hpy⟩ := mem_map_iff.mp hy
    have hpR := validChain_mem_edgeR hchain p hp
    rw [← hpy]; exact hpR.2.2.1
  have hnd_ys_h : NoDup (ys.map (·.h)) :=
    nodup_map_of_inj (·.h) hnd_ys (fun a ha b hb hab =>
      inj_of_nodup_map hI.2.1 a (hys_sub_I a ha) b (hys_sub_I b hb) hab)
  have hxs_h_eq : xs.map (·.h) = x0.h :: ys.map (·.h) :=
    validChain_xs_map_h hchain
  have hx0_not_ys_h : x0.h ∉ ys.map (·.h) := by
    intro hm
    have ⟨y, hy, hyh⟩ := mem_map_iff.mp hm
    exact hX1.2.2 y (hys_sub_I y hy) hyh
  have hnd_xs_h : NoDup (xs.map (·.h)) := by
    rw [hxs_h_eq]
    exact .cons hx0_not_ys_h hnd_ys_h
  have hnd_xs : NoDup xs := nodup_of_nodup_map (·.h) hnd_xs_h
  -- Build augmented set `I' = xs ++ (I \ ys)`.
  let I_rem : List (Cand n m) := I.filter (fun y => !memBool y ys)
  let I' : List (Cand n m) := xs ++ I_rem
  have hI'_all : ∀ e, e ∈ I' → e ∈ allCands inc cls := by
    intro e he
    cases mem_append_iff.mp he with
    | inl h1 =>
        cases mem_append_iff.mp h1 with
        | inl h1a =>
            have ⟨p, hp, hpe⟩ := mem_map_iff.mp h1a
            rw [← hpe]
            exact (validChain_mem_edgeR hchain p hp).1
        | inr h1b =>
            cases mem_cons_iff.mp h1b with
            | inl heq => subst heq; exact hX2.1
            | inr hc => cases hc
    | inr h2 =>
        exact hI.1 e (List.mem_filter.mp h2).1
  have hI'_nd_h : NoDup (I'.map (·.h)) := by
    change NoDup ((xs ++ I_rem).map (·.h))
    rw [map_append_list]
    refine nodup_append hnd_xs_h (nodup_filter_map Cand.h _ hI.2.1) ?_
    intro h hh hm
    have ⟨z, hz, hzh⟩ := mem_map_iff.mp hm
    have ⟨hzI, hznot_b⟩ := List.mem_filter.mp hz
    have hznot : z ∉ ys := (memBool_eq_false z ys).mp ((bool_not_eq_true _).mp hznot_b)
    rw [hxs_h_eq] at hh
    cases mem_cons_iff.mp hh with
    | inl hh0 =>
        rw [hh0] at hzh
        exact hX1.2.2 z hzI hzh
    | inr hhys =>
        have ⟨y, hy, hyh⟩ := mem_map_iff.mp hhys
        have hyz : y = z :=
          inj_of_nodup_map hI.2.1 y (hys_sub_I y hy) z hzI (hyh.trans hzh.symm)
        subst hyz
        exact hznot hy
  have hI'_nd : NoDup I' := nodup_of_nodup_map (·.h) hI'_nd_h
  -- Prove `IsForest (colorFilter I' c)` for each color `c : Bool`.
  have hI'_forest : ∀ c : Bool, IsForest (colorFilter I' c) := by
    intro c
    let F := colorFilter I c
    have hforF : IsForest F := isCommonIndep_forest_color hI c
    let ps_c := ps.filter (fun p => p.1.color == c)
    let qs := rev ps_c
    have hps_c_mem : ∀ p, p ∈ ps_c →
        p.1 ∉ F ∧ p.2 ∈ F ∧ OnPath F p.1.u p.1.v p.2 := by
      intro p hp
      have ⟨hp_ps, hpc⟩ := List.mem_filter.mp hp
      have hc1 : p.1.color = c := beq_iff_eq.mp hpc
      have hpR := validChain_mem_edgeR hchain p hp_ps
      have hc2 : p.2.color = c := hpR.2.2.2.1.symm.trans hc1
      refine ⟨fun hm => hpR.2.1 (mem_colorFilter_iff.mp hm).1,
              mem_colorFilter_iff.mpr ⟨hpR.2.2.1, hc2⟩, ?_⟩
      have hon := hpR.2.2.2.2
      rw [hc1] at hon
      exact hon
    have hnd_ps_fst : NoDup (ps.map Prod.fst) := by
      have hxs_nd : NoDup (ps.map Prod.fst ++ [xe]) := hnd_xs
      -- Sublist prefix of NoDup append is NoDup
      have hsub_nd : ∀ {l1 l2 : List (Cand n m)}, NoDup (l1 ++ l2) → NoDup l1 := by
        intro l1 l2
        induction l1 with
        | nil => intro _; exact .nil
        | cons a l1 ih =>
            intro h
            cases h with
            | cons ha hnd =>
                exact .cons (fun hm => ha (mem_append_iff.mpr (Or.inl hm))) (ih hnd)
      exact hsub_nd hxs_nd
    have hnd_qs_fst : NoDup (qs.map Prod.fst) := by
      rw [map_rev]
      exact nodup_rev (nodup_filter_map Prod.fst _ hnd_ps_fst)
    have hnd_qs_snd : NoDup (qs.map Prod.snd) := by
      rw [map_rev]
      exact nodup_rev (nodup_filter_map Prod.snd _ hnd_ys)
    have hqs_split :
        ∀ l1 p2 l2 p1 l3, qs = l1 ++ (p2 :: (l2 ++ (p1 :: l3))) → ¬ OnPath F p1.1.u p1.1.v p2.2 := by
      intro l1 p2 l2 p1 l3 hqs hon
      have hps_c_eq : ps_c = rev l3 ++ (p1 :: (rev l2 ++ (p2 :: rev l1))) := by
        have hr := congrArg rev hqs
        rw [rev_rev] at hr
        rw [hr]
        simp only [rev_append, rev, cons_append_list, nil_append_list, append_assoc_list]
      have ⟨b1, b2, b3, hps_eq⟩ :=
        filter_split2 (fun p : Cand n m × Cand n m => p.1.color == c) ps
          (rev l3) (rev l2) (rev l1) p1 p2 hps_c_eq
      have hp1_in : p1 ∈ ps_c :=
        hps_c_eq.symm ▸ mem_append_iff.mpr (Or.inr (List.Mem.head _))
      have hp2_in : p2 ∈ ps_c :=
        hps_c_eq.symm ▸ mem_append_iff.mpr (Or.inr (List.Mem.tail _
          (mem_append_iff.mpr (Or.inr (List.Mem.head _)))))
      have ⟨hp1_ps, hp1c⟩ := List.mem_filter.mp hp1_in
      have ⟨hp2_ps, hp2c⟩ := List.mem_filter.mp hp2_in
      have hp1R := validChain_mem_edgeR hchain p1 hp1_ps
      have hp2R := validChain_mem_edgeR hchain p2 hp2_ps
      have hc1 : p1.1.color = c := beq_iff_eq.mp hp1c
      have hc2 : p2.2.color = c := hp2R.2.2.2.1.symm.trans (beq_iff_eq.mp hp2c)
      have hEdge : EdgeR inc cls I p1.1 p2.2 := by
        refine ⟨hp1R.1, hp1R.2.1, hp2R.2.2.1, hc1.trans hc2.symm, ?_⟩
        rw [hc1]
        exact hon
      exact hno_shortcut b1 p1 b2 p2 b3 hps_eq hEdge
    have hchord : Chordless F qs :=
      chordless_of_rev_split F qs (fun q hq => hps_c_mem q (mem_rev_iff.mp hq))
        hnd_qs_fst hnd_qs_snd hqs_split
    have ⟨hsw_for, hsw_reach, hsw_mem⟩ := chordless_swaps_forest hforF hchord
    -- Characterize membership in `colorFilter I' c`.
    have hmem_iff_base :
        ∀ e, e ∈ colorFilter I' c ↔
          (e = xe ∧ xe.color = c) ∨ e ∈ applySwaps F qs := by
      intro e
      rw [mem_colorFilter_iff, hsw_mem]
      constructor
      · intro ⟨heI', hec⟩
        cases mem_append_iff.mp heI' with
        | inl hxs =>
            cases mem_append_iff.mp hxs with
            | inl hfst =>
                have ⟨p, hp, hpe⟩ := mem_map_iff.mp hfst
                have hp_c : p ∈ ps_c :=
                  List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr (hpe.symm ▸ hec)⟩
                exact Or.inr (Or.inl (mem_map_iff.mpr ⟨p, mem_rev_iff.mpr hp_c, hpe⟩))
            | inr hxe =>
                cases mem_cons_iff.mp hxe with
                | inl heq => subst heq; exact Or.inl ⟨rfl, hec⟩
                | inr hc => cases hc
        | inr hrem =>
            have ⟨heI, henot_b⟩ := List.mem_filter.mp hrem
            have henot_ys : e ∉ ys :=
              (memBool_eq_false e ys).mp ((bool_not_eq_true _).mp henot_b)
            refine Or.inr (Or.inr ⟨mem_colorFilter_iff.mpr ⟨heI, hec⟩, ?_⟩)
            intro hm
            have ⟨q, hq, hqe⟩ := mem_map_iff.mp hm
            have hq_ps : q ∈ ps := (List.mem_filter.mp (mem_rev_iff.mp hq)).1
            exact henot_ys (mem_map_iff.mpr ⟨q, hq_ps, hqe⟩)
      · intro h
        cases h with
        | inl hxe =>
            have ⟨heq, hxec⟩ := hxe
            subst heq
            exact ⟨mem_append_iff.mpr (Or.inl (mem_append_iff.mpr (Or.inr (List.Mem.head _)))), hxec⟩
        | inr hsw =>
            cases hsw with
            | inl hfst =>
                have ⟨q, hq, hqe⟩ := mem_map_iff.mp hfst
                have ⟨hq_ps, hqc⟩ := List.mem_filter.mp (mem_rev_iff.mp hq)
                refine ⟨mem_append_iff.mpr (Or.inl (mem_append_iff.mpr
                  (Or.inl (mem_map_iff.mpr ⟨q, hq_ps, hqe⟩)))), ?_⟩
                rw [← hqe]; exact beq_iff_eq.mp hqc
            | inr hrem2 =>
                have ⟨heF, henot_snd⟩ := hrem2
                have ⟨heI, hec⟩ := mem_colorFilter_iff.mp heF
                have henot_ys : e ∉ ys := by
                  intro hm
                  have ⟨p, hp_ps, hpe⟩ := mem_map_iff.mp hm
                  have hpR := validChain_mem_edgeR hchain p hp_ps
                  have hp1c : p.1.color = c := hpR.2.2.2.1.trans (hpe.symm ▸ hec)
                  have hp_c : p ∈ ps_c := List.mem_filter.mpr ⟨hp_ps, beq_iff_eq.mpr hp1c⟩
                  exact henot_snd (mem_map_iff.mpr ⟨p, mem_rev_iff.mpr hp_c, hpe⟩)
                refine ⟨mem_append_iff.mpr (Or.inr (List.mem_filter.mpr
                  ⟨heI, (bool_not_eq_true _).mpr ((memBool_eq_false e ys).mpr henot_ys)⟩)), hec⟩
    have hnd_col : NoDup (colorFilter I' c) := nodup_filter _ hI'_nd
    cases decEq xe.color c with
    | isTrue hxec =>
        have hnot_reach_sw : ¬ Reachable (applySwaps F qs) xe.u xe.v := by
          intro hr
          have hrF := (hsw_reach xe.u xe.v).mp hr
          have hx2n := hX2.2.2
          rw [hxec] at hx2n
          exact hx2n hrF
        have hfor_xe : IsForest (xe :: applySwaps F qs) := isForest_cons hsw_for hnot_reach_sw
        refine isForest_of_equiv hnd_col (fun e => ?_) hfor_xe
        rw [mem_cons_iff, hmem_iff_base]
        exact ⟨fun h => by cases h with | inl h1 => exact Or.inl ⟨h1, hxec⟩ | inr h2 => exact Or.inr h2,
               fun h => by cases h with | inl h1 => exact Or.inl h1.1 | inr h2 => exact Or.inr h2⟩
    | isFalse hxec =>
        refine isForest_of_equiv hnd_col (fun e => ?_) hsw_for
        rw [hmem_iff_base]
        exact ⟨fun h => Or.inr h,
               fun h => by cases h with | inl h1 => exact absurd h1.2 hxec | inr h2 => exact h2⟩
  -- `I'` is common independent with `I'.length = I.length + 1`, contradicting `hmax`.
  have hI'_indep : IsCommonIndep inc cls I' :=
    ⟨hI'_all, hI'_nd_h, hI'_forest false, hI'_forest true⟩
  have hlen_I' : I'.length = I.length + 1 := by
    have hI_split : (I.filter (fun y => memBool y ys)).length + I_rem.length = I.length := by
      dsimp [I_rem]
      rw [length_filter_eq_countP, length_filter_eq_countP]
      exact countP_add_not (fun y => memBool y ys) I
    have hfilt_eq_ys : (I.filter (fun y => memBool y ys)).length = ys.length := by
      refine length_eq_of_nodup_equiv (nodup_filter _ (nodup_of_nodup_map (·.h) hI.2.1)) hnd_ys ?_
      intro y
      rw [List.mem_filter, memBool_eq_true]
      exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨hys_sub_I y h2, h2⟩⟩
    have hxs_len : xs.length = ys.length + 1 := by
      dsimp [xs, ys]
      rw [length_append_list, length_map_list, length_map_list]
      rfl
    dsimp [I']
    rw [length_append_list]
    omega
  have hle := hmax I' hI'_indep
  omega

/-! ### Case 2: No Augmenting Chain Implies `2 * n ≤ I.length + 2` -/

private def ReachOut {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (I : List (Cand n m)) (x : Cand n m) : Prop :=
  ∃ x0 ps, X1 inc cls I x0 ∧ ValidChain inc cls I x0 ps x

private def ReachIn {n m : Nat} (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (I : List (Cand n m)) (y : Cand n m) : Prop :=
  ∃ x, ReachOut inc cls I x ∧ EdgeR inc cls I x y

private theorem reachOut_of_X1 {n m : Nat} {inc : Fin m → Fin n → Bool}
    {cls : Fin m → EdgeColor} {I : List (Cand n m)} {x : Cand n m}
    (h : X1 inc cls I x) : ReachOut inc cls I x :=
  ⟨x, [], h, ValidChain.nil rfl h.1 h.2.1⟩

private theorem reachOut_of_edgeL {n m : Nat} {inc : Fin m → Fin n → Bool}
    {cls : Fin m → EdgeColor} {I : List (Cand n m)} {y x' : Cand n m}
    (hy : ReachIn inc cls I y) (hL : EdgeL inc cls I y x') :
    ReachOut inc cls I x' := by
  have ⟨x, ⟨x0, ps, hX1, hc⟩, hR⟩ := hy
  refine ⟨x0, ps ++ [(x, y)], hX1, ?_⟩
  exact validChain_append hc
    (ValidChain.cons rfl hR hL (ValidChain.nil rfl hL.2.1 hL.2.2.1))

private theorem no_augment_lower_bound {n m : Nat}
    (inc : Fin m → Fin n → Bool) (cls : Fin m → EdgeColor)
    (hcut : ∀ p1 p2 : Fin n → Fin n,
      numParts p1 + numParts p2 ≤ phi inc cls p1 p2 + 2)
    (I : List (Cand n m)) (hI : IsCommonIndep inc cls I)
    (hno : ¬ ∃ x0 ps xe, X1 inc cls I x0 ∧ X2 inc cls I xe ∧ ValidChain inc cls I x0 ps xe) :
    2 * n ≤ I.length + 2 := by
  let inR (y : Cand n m) : Bool := propBool (ReachIn inc cls I y)
  let R0 : List (Cand n m) := (colorFilter I false).filter inR
  let R1 : List (Cand n m) := (colorFilter I true).filter inR
  let p1 : Fin n → Fin n := compRep R0
  let p2 : Fin n → Fin n := compRep R1
  have hforR0 : IsForest R0 :=
    isForest_of_subset (nodup_filter _ hI.2.2.1.1) (fun e he => (List.mem_filter.mp he).1) hI.2.2.1
  have hforR1 : IsForest R1 :=
    isForest_of_subset (nodup_filter _ hI.2.2.2.1) (fun e he => (List.mem_filter.mp he).1) hI.2.2.2
  have hcnt_R0 : numParts p1 + R0.length = n := forest_numParts_add_length R0 hforR0
  have hcnt_R1 : numParts p2 + R1.length = n := forest_numParts_add_length R1 hforR1
  have hI_inR : I.countP inR = R0.length + R1.length := by
    have hlen : ∀ (L : List (Cand n m)),
        L.countP inR =
        ((colorFilter L false).filter inR).length + ((colorFilter L true).filter inR).length := by
      intro L
      induction L with
      | nil => rfl
      | cons a l ih =>
          rw [countP_cons_b2n]
          unfold colorFilter at ih ⊢
          cases hc : a.color <;> cases hr : inR a <;>
            simp [hc, hr, b2n, ih] <;> omega
    exact hlen I
  -- Key closure: any `x` with `ReachOut x` has endpoints in the same component of `R_{x.color}`.
  have hreachOut_same :
      ∀ x, ReachOut inc cls I x →
        (if x.color then p2 else p1) x.u = (if x.color then p2 else p1) x.v := by
    intro x hxR
    have ⟨x0, ps, hX1, hc⟩ := hxR
    have ⟨hx_all, hx_out⟩ := validChain_end_out hc
    have hnotX2 : ¬ X2 inc cls I x := fun hx2 => hno ⟨x0, ps, x, hX1, hx2, hc⟩
    have hreach_Ic : Reachable (colorFilter I x.color) x.u x.v := by
      cases Classical.em (Reachable (colorFilter I x.color) x.u x.v) with
      | inl hr => exact hr
      | inr hnr => exact absurd ⟨hx_all, hx_out, hnr⟩ hnotX2
    let D := (colorFilter I x.color).filter (fun y => !inR y)
    have hdel_reach : Reachable (delList D (colorFilter I x.color)) x.u x.v := by
      apply reach_delList D (colorFilter I x.color) (isCommonIndep_forest_color hI x.color) hreach_Ic
      intro y hyD hyIc
      have hnot_inR : ¬ ReachIn inc cls I y :=
        (propBool_eq_false _).mp ((bool_not_eq_true _).mp (List.mem_filter.mp hyD).2)
      have ⟨hyI, hyc⟩ := mem_colorFilter_iff.mp hyIc
      have hnotEdgeR : ¬ EdgeR inc cls I x y := fun hE => hnot_inR ⟨x, hxR, hE⟩
      cases Classical.em (Reachable (delElem y (colorFilter I x.color)) x.u x.v) with
      | inl hr => exact hr
      | inr hnr =>
          exact absurd ⟨hx_all, hx_out, hyI, hyc.symm, hreach_Ic, hyIc, hnr⟩ hnotEdgeR
    have hsub_R : ∀ e, e ∈ delList D (colorFilter I x.color) →
        e ∈ (colorFilter I x.color).filter inR := by
      intro e he
      have ⟨heIc, henotD⟩ := (mem_delList_iff D (colorFilter I x.color) e).mp he
      cases hin : inR e
      · exfalso
        exact henotD (List.mem_filter.mpr ⟨heIc, by simp [hin]⟩)
      · exact List.mem_filter.mpr ⟨heIc, hin⟩
    have hreach_Rc : Reachable ((colorFilter I x.color).filter inR) x.u x.v :=
      reach_mono hsub_R hdel_reach
    cases hc_eq : x.color
    · rw [ite_eq_right (by decide)]
      rw [hc_eq] at hreach_Rc
      exact (compRep_eq_iff R0 x.u x.v).mpr hreach_Rc
    · rw [ite_eq_left rfl]
      rw [hc_eq] at hreach_Rc
      exact (compRep_eq_iff R1 x.u x.v).mpr hreach_Rc
  -- Contrapositively, any valid candidate crossing `p_{x.color}` yields a `y ∈ I \ ReachIn` with `y.h = x.h`.
  have hcross_witness :
      ∀ x, x ∈ allCands inc cls →
        (if x.color then p2 else p1) x.u ≠ (if x.color then p2 else p1) x.v →
        ∃ y, y ∈ I ∧ y.h = x.h ∧ inR y = false := by
    intro x hx_all hne
    cases Classical.em (x ∈ I) with
    | inl hxI =>
        refine ⟨x, hxI, rfl, ?_⟩
        cases hin : inR x
        · rfl
        · exfalso
          apply hne
          cases hc_eq : x.color
          · rw [ite_eq_right (by decide)]
            have hxR0 : x ∈ R0 :=
              List.mem_filter.mpr ⟨mem_colorFilter_iff.mpr ⟨hxI, hc_eq⟩, hin⟩
            exact (compRep_eq_iff R0 x.u x.v).mpr (reach_step_u_v hxR0)
          · rw [ite_eq_left rfl]
            have hxR1 : x ∈ R1 :=
              List.mem_filter.mpr ⟨mem_colorFilter_iff.mpr ⟨hxI, hc_eq⟩, hin⟩
            exact (compRep_eq_iff R1 x.u x.v).mpr (reach_step_u_v hxR1)
    | inr hxnotI =>
        have hnot_out : ¬ ReachOut inc cls I x := fun h => hne (hreachOut_same x h)
        have hnot_X1 : ¬ X1 inc cls I x := fun h => hnot_out (reachOut_of_X1 h)
        have ⟨y, hyI, hyh⟩ : ∃ y, y ∈ I ∧ y.h = x.h := by
          cases Classical.em (∃ y, y ∈ I ∧ y.h = x.h) with
          | inl hex => exact hex
          | inr hno_y =>
              exfalso
              apply hnot_X1
              refine ⟨hx_all, hxnotI, fun y hyI hyh => hno_y ⟨y, hyI, hyh⟩⟩
        refine ⟨y, hyI, hyh, ?_⟩
        cases hin : inR y
        · rfl
        · exfalso
          have hyR : ReachIn inc cls I y := (propBool_eq_true _).mp hin
          have hL : EdgeL inc cls I y x := ⟨hyI, hx_all, hxnotI, hyh⟩
          exact hnot_out (reachOut_of_edgeL hyR hL)
  -- Every `h` counted in `phi inc cls p1 p2` maps into `(I.filter (fun y => !inR y)).map (·.h)`.
  let outH : List (Fin m) := (I.filter (fun y => !inR y)).map (·.h)
  have hphi_sub : ∀ h, h ∈ (List.finRange m).filter (phiPred inc cls p1 p2) → h ∈ outH := by
    intro h hh
    have hpred : phiPred inc cls p1 p2 h = true := (List.mem_filter.mp hh).2
    have ⟨col, hallow, hcross⟩ :
        ∃ col : Bool, colorAllowed (cls h) col = true ∧
          crossesPart inc (if col then p2 else p1) h = true := by
      unfold phiPred at hpred
      cases hcls : cls h
      · rw [hcls] at hpred
        cases (bool_or_eq_true _ _).mp hpred with
        | inl h1 => exact ⟨false, by simp [colorAllowed], by rw [ite_eq_right (by decide)]; exact h1⟩
        | inr h2 => exact ⟨true, by simp [colorAllowed], by rw [ite_eq_left rfl]; exact h2⟩
      · rw [hcls] at hpred
        exact ⟨false, by simp [colorAllowed], by rw [ite_eq_right (by decide)]; exact hpred⟩
      · rw [hcls] at hpred
        exact ⟨true, by simp [colorAllowed], by rw [ite_eq_left rfl]; exact hpred⟩
    unfold crossesPart at hcross
    have ⟨u, _, hu_and⟩ := (list_any_eq_true _ _).mp hcross
    have ⟨hu_inc, hv_any⟩ := (bool_and_eq_true _ _).mp hu_and
    have ⟨v, _, hv_and⟩ := (list_any_eq_true _ _).mp hv_any
    have ⟨hv_inc, hp_ne_b⟩ := (bool_and_eq_true _ _).mp hv_and
    have hp_ne : (if col then p2 else p1) u ≠ (if col then p2 else p1) v :=
      (fin_bne_iff _ _).mp hp_ne_b
    have huv_ne : u.val ≠ v.val := fun heq => hp_ne (congrArg _ (Fin.ext heq))
    have ⟨a, b, hab_lt, ha_inc, hb_inc, hab_ne⟩ :
        ∃ a b : Fin n, a.val < b.val ∧ inc h a = true ∧ inc h b = true ∧
          (if col then p2 else p1) a ≠ (if col then p2 else p1) b := by
      cases Nat.lt_or_ge u.val v.val with
      | inl hlt => exact ⟨u, v, hlt, hu_inc, hv_inc, hp_ne⟩
      | inr hge => exact ⟨v, u, by omega, hv_inc, hu_inc, fun h => hp_ne h.symm⟩
    let x : Cand n m := ⟨h, col, a, b⟩
    have hlt_b : decide (a.val < b.val) = true := decide_eq_true hab_lt
    have hx_all : x ∈ allCands inc cls := by
      rw [mem_allCands_iff]
      unfold validCand
      simp [x, hallow, hlt_b, ha_inc, hb_inc]
    have ⟨y, hyI, hyh, hynot⟩ := hcross_witness x hx_all hab_ne
    exact mem_map_iff.mpr ⟨y, List.mem_filter.mpr ⟨hyI, by simp [hynot]⟩, hyh⟩
  have hphi_le : phi inc cls p1 p2 ≤ I.countP (fun y => !inR y) := by
    unfold phi
    rw [← length_filter_eq_countP, ← length_filter_eq_countP]
    have hle := length_le_of_nodup_subset (nodup_filter _ (nodup_finRange m)) hphi_sub
    dsimp [outH] at hle
    rw [length_map_list] at hle
    exact hle
  have hI_total : I.countP inR + I.countP (fun y => !inR y) = I.length :=
    countP_add_not inR I
  have hcut_p := hcut p1 p2
  omega

/-! ## 7. Projection to Trimmed Spanning Trees & Main Exported Theorems -/

private def toTrimEdge {n m : Nat} (c : Cand n m) : Fin m × Fin n × Fin n :=
  (c.h, c.u, c.v)

private theorem toTrimEdge_inj_same_color {n m : Nat} {c : Bool} {e1 e2 : Cand n m}
    (hc1 : e1.color = c) (hc2 : e2.color = c) (heq : toTrimEdge e1 = toTrimEdge e2) :
    e1 = e2 := by
  cases e1 with
  | mk h1 c1 u1 v1 =>
      cases e2 with
      | mk h2 c2 u2 v2 =>
          unfold toTrimEdge at heq
          dsimp only at hc1 hc2 heq
          injection heq with hh huv
          injection huv with hu hv
          have hcol : c1 = c2 := hc1.trans hc2.symm
          subst hh; subst hcol; subst hu; subst hv
          rfl

private theorem map_delElem_of_inj {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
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
          exact map_delElem_of_inj f (fun y hy => hinj y (List.Mem.tail _ hy))
      | isFalse hxa =>
          have hfne : f x ≠ f a := fun h => hxa (hinj x (List.Mem.head _) h)
          rw [ite_eq_right hxa, ite_eq_right hfne]
          exact congrArg (f x :: ·) (map_delElem_of_inj f (fun y hy => hinj y (List.Mem.tail _ hy)))

private theorem reach_to_trimReach {n m : Nat} {F : List (Cand n m)} {x y : Fin n}
    (h : Reachable F x y) : TrimReach (F.map toTrimEdge) x y := by
  induction h with
  | refl z => exact TrimReach.refl z
  | step e he hlink _ ih =>
      exact TrimReach.step (toTrimEdge e) (mem_map_iff.mpr ⟨e, he, rfl⟩) hlink ih

private theorem trimReach_to_reach {n m : Nat} {F : List (Cand n m)} {x y : Fin n}
    (h : TrimReach (F.map toTrimEdge) x y) : Reachable F x y := by
  induction h with
  | refl z => exact Reachable.refl z
  | step t ht hlink _ ih =>
      have ⟨e, he, hte⟩ := mem_map_iff.mp ht
      subst hte
      exact Reachable.step e he hlink ih

private theorem isForest_to_trimAcyclic {n m : Nat} {F : List (Cand n m)} {c : Bool}
    (hcol : ∀ e, e ∈ F → e.color = c) (hfor : IsForest F) :
    TrimAcyclic (F.map toTrimEdge) := by
  refine ⟨nodup_map_of_inj toTrimEdge hfor.1 (fun a ha b hb hab =>
    toTrimEdge_inj_same_color (hcol a ha) (hcol b hb) hab), ?_⟩
  intro t ht hreach
  have ⟨e, he, hte⟩ := mem_map_iff.mp ht
  subst hte
  have hdel : (delElem e F).map toTrimEdge = delElem (toTrimEdge e) (F.map toTrimEdge) :=
    map_delElem_of_inj toTrimEdge (fun x hx hfx =>
      toTrimEdge_inj_same_color (hcol x hx) (hcol e he) hfx)
  rw [← hdel] at hreach
  exact hfor.2 e he (trimReach_to_reach hreach)

/-- **2-Color Restricted Hypergraph Trimming Packing Theorem** (Lemma 4 of `reference/A_independent.md`).
Given a finite vertex set `Fin n` (`0 < n`), hyperedges `Fin m` with incidence `inc`
and color classes `cls : Fin m → EdgeColor`, if every pair of partitions `(p1, p2)` of `Fin n`
satisfies `numParts p1 + numParts p2 ≤ phi inc cls p1 p2 + 2`, then there exist two
hyperedge-ID-disjoint trimmed spanning trees `T1` (avoiding `.only2`) and `T2` (avoiding `.only1`)
on `Fin n`, each of length `n - 1`, connected, and acyclic. -/
theorem hypergraph_two_tree_packing
    {n m : Nat} (hn : 0 < n)
    (inc : Fin m → Fin n → Bool)
    (cls : Fin m → EdgeColor)
    (hcut : ∀ p1 p2 : Fin n → Fin n,
      numParts p1 + numParts p2 ≤ phi inc cls p1 p2 + 2) :
    ∃ T1 T2 : List (Fin m × Fin n × Fin n),
      (∀ e ∈ T1, cls e.1 ≠ .only2 ∧ inc e.1 e.2.1 = true ∧ inc e.1 e.2.2 = true ∧ e.2.1 ≠ e.2.2) ∧
      (∀ e ∈ T2, cls e.1 ≠ .only1 ∧ inc e.1 e.2.1 = true ∧ inc e.1 e.2.2 = true ∧ e.2.1 ≠ e.2.2) ∧
      NoDup (T1.map Prod.fst) ∧
      NoDup (T2.map Prod.fst) ∧
      (∀ e1 ∈ T1, ∀ e2 ∈ T2, e1.1 ≠ e2.1) ∧
      T1.length = n - 1 ∧
      T2.length = n - 1 ∧
      TrimConnected T1 ∧
      TrimAcyclic T1 ∧
      TrimConnected T2 ∧
      TrimAcyclic T2 := by
  have ⟨I, hI, hmax⟩ := exists_max_commonIndep inc cls
  have hno_aug : ¬ ∃ x0 ps xe, X1 inc cls I x0 ∧ X2 inc cls I xe ∧
      ValidChain inc cls I x0 ps xe :=
    fun hex => augment_contradiction hI hmax hex
  have hlb : 2 * n ≤ I.length + 2 := no_augment_lower_bound inc cls hcut I hI hno_aug
  let F1 := colorFilter I false
  let F2 := colorFilter I true
  have hlen_sum : F1.length + F2.length = I.length := length_colorFilter_add I
  have h1_lt : F1.length + 1 ≤ n := forest_length_lt hn F1 hI.2.2.1
  have h2_lt : F2.length + 1 ≤ n := forest_length_lt hn F2 hI.2.2.2
  have h1_len : F1.length = n - 1 := by omega
  have h2_len : F2.length = n - 1 := by omega
  have h1_parts : numParts (compRep F1) = 1 := by
    have h := forest_numParts_add_length F1 hI.2.2.1
    omega
  have h2_parts : numParts (compRep F2) = 1 := by
    have h := forest_numParts_add_length F2 hI.2.2.2
    omega
  let T1 := F1.map toTrimEdge
  let T2 := F2.map toTrimEdge
  refine ⟨T1, T2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ⟨e, he, hte⟩ := mem_map_iff.mp ht
    subst hte
    have ⟨heI, hecol⟩ := mem_colorFilter_iff.mp he
    have hv := (mem_allCands_iff inc cls e).mp (hI.1 e heI)
    unfold validCand at hv
    have ⟨hv1, hinc_v⟩ := (bool_and_eq_true _ _).mp hv
    have ⟨hv2, hinc_u⟩ := (bool_and_eq_true _ _).mp hv1
    have ⟨hallow, hlt_b⟩ := (bool_and_eq_true _ _).mp hv2
    have hlt : e.u.val < e.v.val := of_decide_eq_true hlt_b
    refine ⟨?_, hinc_u, hinc_v, fun huv => by
      have hval : e.u.val = e.v.val := congrArg Fin.val huv
      omega⟩
    intro hcls
    dsimp [toTrimEdge] at hcls
    rw [hcls, hecol] at hallow
    cases hallow
  · intro t ht
    have ⟨e, he, hte⟩ := mem_map_iff.mp ht
    subst hte
    have ⟨heI, hecol⟩ := mem_colorFilter_iff.mp he
    have hv := (mem_allCands_iff inc cls e).mp (hI.1 e heI)
    unfold validCand at hv
    have ⟨hv1, hinc_v⟩ := (bool_and_eq_true _ _).mp hv
    have ⟨hv2, hinc_u⟩ := (bool_and_eq_true _ _).mp hv1
    have ⟨hallow, hlt_b⟩ := (bool_and_eq_true _ _).mp hv2
    have hlt : e.u.val < e.v.val := of_decide_eq_true hlt_b
    refine ⟨?_, hinc_u, hinc_v, fun huv => by
      have hval : e.u.val = e.v.val := congrArg Fin.val huv
      omega⟩
    intro hcls
    dsimp [toTrimEdge] at hcls
    rw [hcls, hecol] at hallow
    cases hallow
  · dsimp [T1]
    rw [map_comp_list]
    exact nodup_filter_map Cand.h _ hI.2.1
  · dsimp [T2]
    rw [map_comp_list]
    exact nodup_filter_map Cand.h _ hI.2.1
  · intro t1 ht1 t2 ht2 hEq
    have ⟨e1, he1, ht1e⟩ := mem_map_iff.mp ht1
    have ⟨e2, he2, ht2e⟩ := mem_map_iff.mp ht2
    subst ht1e; subst ht2e
    have ⟨he1I, he1c⟩ := mem_colorFilter_iff.mp he1
    have ⟨he2I, he2c⟩ := mem_colorFilter_iff.mp he2
    have he12 : e1 = e2 := inj_of_nodup_map hI.2.1 e1 he1I e2 he2I hEq
    subst he12
    rw [he1c] at he2c
    cases he2c
  · dsimp [T1]; rw [length_map_list]; exact h1_len
  · dsimp [T2]; rw [length_map_list]; exact h2_len
  · intro x y
    exact reach_to_trimReach (reachable_of_numParts_eq_one F1 h1_parts x y)
  · exact isForest_to_trimAcyclic (fun e he => (mem_colorFilter_iff.mp he).2) hI.2.2.1
  · intro x y
    exact reach_to_trimReach (reachable_of_numParts_eq_one F2 h2_parts x y)
  · exact isForest_to_trimAcyclic (fun e he => (mem_colorFilter_iff.mp he).2) hI.2.2.2

/-! ## 8. Bridge Utility: `TrimAcyclic` Forbids Nonempty Closed Trails -/

private theorem trimWalk_to_trimReach_del {n m : Nat} {T : List (Fin m × Fin n × Fin n)}
    {e0 : Fin m × Fin n × Fin n} {x y : Fin n}
    (w : TrimWalk T x y) (hnot : e0 ∉ w.edges) :
    TrimReach (delElem e0 T) x y := by
  induction w with
  | nil z => exact TrimReach.refl z
  | cons e he hlink rest ih =>
      have hne : e ≠ e0 := fun heq => hnot (mem_cons_iff.mpr (Or.inl heq.symm))
      have hnot' : e0 ∉ rest.edges := fun hm => hnot (mem_cons_iff.mpr (Or.inr hm))
      exact TrimReach.step e (mem_delElem_iff.mpr ⟨he, hne⟩) hlink (ih hnot')

private theorem trimReach_symm {n m : Nat} {T : List (Fin m × Fin n × Fin n)} {a b : Fin n}
    (h : TrimReach T a b) : TrimReach T b a := by
  induction h with
  | refl z => exact TrimReach.refl z
  | step e he hlink _ ih =>
      have htrans : ∀ {u v w : Fin n}, TrimReach T u v → TrimReach T v w → TrimReach T u w := by
        intro u v w h1 h2
        induction h1 with
        | refl _ => exact h2
        | step e' he' hl' _ ih' => exact TrimReach.step e' he' hl' (ih' h2)
      cases hlink with
      | inl h1 => exact htrans ih (TrimReach.step e he (Or.inr h1) (TrimReach.refl _))
      | inr h2 => exact htrans ih (TrimReach.step e he (Or.inl h2) (TrimReach.refl _))

/-- Any bridge-acyclic trimmed edge list `T` admits no nonempty closed trail (no closed walk
with duplicate-free edge list). -/
theorem trimAcyclic_no_closed_trail {n m : Nat} {T : List (Fin m × Fin n × Fin n)}
    (hacyc : TrimAcyclic T) (x : Fin n) (w : TrimWalk T x x) (hnd : NoDup w.edges) :
    w.edges = [] := by
  cases w with
  | nil _ => rfl
  | cons e he hlink rest =>
      cases hnd with
      | cons hnot _ =>
          have hreach := trimWalk_to_trimReach_del rest hnot
          cases hlink with
          | inl h1 =>
              have ⟨hu, hv⟩ := h1
              rw [← hu, ← hv] at hreach
              exact absurd (trimReach_symm hreach) (hacyc.2 e he)
          | inr h2 =>
              have ⟨hu, hv⟩ := h2
              rw [← hu, ← hv] at hreach
              exact absurd hreach (hacyc.2 e he)

end Kriesell
