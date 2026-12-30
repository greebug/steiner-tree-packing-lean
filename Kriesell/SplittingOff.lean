/-
  Kriesell/SplittingOff.lean
  Self-contained elementary proof of terminal-cut splitting-off for even `L`
  (and Claim A specialization at `L = 6` integrated with `Kriesell.GraphOps`).

  Pure Lean 4 core (`import Kriesell.GraphOps` only): zero Mathlib imports,
  zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Kriesell.GraphOps

namespace Kriesell

open KriesellPilot

/-! ## 1. Core Definitions -/

/-- Singleton indicator `{w}` on `Fin n`. -/
def singleton {n : Nat} (w : Fin n) : Fin n → Bool :=
  fun x => x == w

/-- Pointwise subset inclusion on `Fin n → Bool`. -/
def setSubset {n : Nat} (X Y : Fin n → Bool) : Prop :=
  ∀ x : Fin n, X x = true → Y x = true

/-- `G` has no loop incident to `w`. -/
def NoLoopsAt {n m : Nat} (G : Multigraph n m) (w : Fin n) : Prop :=
  ∀ e : Fin m, ¬ (G.u e = w ∧ G.v e = w)

/-- No cut of size `1` separates `w` from a nonempty vertex set. -/
def NoBridgeAt {n m : Nat} (G : Multigraph n m) (w : Fin n) : Prop :=
  ∀ Y : Fin n → Bool, NonemptySet Y → Y w = false → G.cutSize Y ≠ 1

/-- Every edge of `G` crosses some tight `L`-cut separating `S`. -/
def EdgeCritical {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool) (L : Nat) : Prop :=
  ∀ e : Fin m, ∃ X : Fin n → Bool,
    IsTerminalCut S X ∧ G.crosses X e = true ∧ G.cutSize X = L

/-- A cut shore `X` avoiding `w` and separating terminals `S`. -/
def Valid {n : Nat} (S : Fin n → Bool) (w : Fin n) (X : Fin n → Bool) : Prop :=
  X w = false ∧ IsTerminalCut S X

/-- A valid cut shore `X` of exact size `L`. -/
def Tight {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool) (L : Nat)
    (w : Fin n) (X : Fin n → Bool) : Prop :=
  Valid S w X ∧ G.cutSize X = L

/-- A valid cut shore `X` of size at most `L + 1`. -/
def Dangerous {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool) (L : Nat)
    (w : Fin n) (X : Fin n → Bool) : Prop :=
  Valid S w X ∧ G.cutSize X ≤ L + 1

/-- Inclusion-maximal tight cut shore avoiding `w`. -/
def MaxTight {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool) (L : Nat)
    (w : Fin n) (T : Fin n → Bool) : Prop :=
  Tight G S L w T ∧ ∀ T' : Fin n → Bool, Tight G S L w T' → setSubset T T' → setSubset T' T

/-- Neighbor predicate `x ∈ N_w`: `x ≠ w` joined to `w` by some edge. -/
def IsNeighbor {n m : Nat} (G : Multigraph n m) (w x : Fin n) : Prop :=
  x ≠ w ∧ ∃ e : Fin m, G.isLink e w x

/-- `x ∈ R`: neighbor of `w` lying in no tight set. -/
def InR {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool) (L : Nat)
    (w x : Fin n) : Prop :=
  IsNeighbor G w x ∧ ¬ ∃ T : Fin n → Bool, Tight G S L w T ∧ T x = true

/-- Lexicographic score `(n + 1) * d(w, X) + |X|` for choosing maximal dangerous sets. -/
def score {n m : Nat} (G : Multigraph n m) (w : Fin n) (X : Fin n → Bool) : Nat :=
  (n + 1) * G.crossEdges (singleton w) X + setCard X

/-! ## 2. Elementary Helpers (`exists_max_of_bounded`, `countP`, `crossEdges`, `score`) -/

/-- Classical finite maximization of a `Nat`-valued bounded function on any nonempty predicate. -/
theorem exists_max_of_bounded {α : Type u} (P : α → Prop) (f : α → Nat) (M : Nat)
    (hbound : ∀ x, P x → f x ≤ M)
    (hne : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  induction M with
  | zero =>
    have ⟨x0, hx0⟩ := hne
    exact ⟨x0, hx0, fun y hy => by have := hbound y hy; omega⟩
  | succ M ih =>
    cases Classical.em (∃ x, P x ∧ f x = M + 1) with
    | inl h =>
      have ⟨x, hx, hfx⟩ := h
      exact ⟨x, hx, fun y hy => by have := hbound y hy; omega⟩
    | inr hno =>
      apply ih
      intro x hx
      have hle := hbound x hx
      cases Classical.em (f x = M + 1) with
      | inl heq => exact absurd ⟨x, hx, heq⟩ hno
      | inr hne' => omega

theorem beq_eq_false_of_ne {n : Nat} {a b : Fin n} (h : a ≠ b) : (a == b) = false := by
  cases hab : (a == b)
  · rfl
  · exact absurd (beq_iff_eq.mp hab) h

theorem ne_of_beq_eq_false {n : Nat} {a b : Fin n} (h : (a == b) = false) : a ≠ b := by
  intro heq
  rw [heq, beq_self_eq_true] at h
  cases h

theorem singleton_self {n : Nat} (w : Fin n) : singleton w w = true :=
  beq_self_eq_true w

theorem singleton_eq_true_iff {n : Nat} (w x : Fin n) : singleton w x = true ↔ x = w :=
  beq_iff_eq

theorem singleton_ne {n : Nat} {w x : Fin n} (h : x ≠ w) : singleton w x = false :=
  beq_eq_false_of_ne h

theorem isLink_other_eq {n m : Nat} {G : Multigraph n m} {e : Fin m} {w x y : Fin n}
    (h1 : G.isLink e w x) (h2 : G.isLink e w y) (hyw : y ≠ w) : x = y := by
  cases isLink_eq_pairs h1 h2 with
  | inl h => exact h.2
  | inr h => exact absurd h.1.symm hyw

theorem countP_add2_le {α : Type u} (p1 p2 q : α → Bool)
    (hpt : ∀ a : α, b2n (p1 a) + b2n (p2 a) ≤ b2n (q a)) :
    ∀ l : List α, l.countP p1 + l.countP p2 ≤ l.countP q
  | [] => by simp
  | a :: l => by
      have ih := countP_add2_le p1 p2 q hpt l
      have ha := hpt a
      simp only [countP_cons_b2n]
      omega

theorem countP_add3_le {α : Type u} (p1 p2 p3 q : α → Bool)
    (hpt : ∀ a : α, b2n (p1 a) + b2n (p2 a) + b2n (p3 a) ≤ b2n (q a)) :
    ∀ l : List α, l.countP p1 + l.countP p2 + l.countP p3 ≤ l.countP q
  | [] => by simp
  | a :: l => by
      have ih := countP_add3_le p1 p2 p3 q hpt l
      have ha := hpt a
      simp only [countP_cons_b2n]
      omega

theorem countP_add2_eq {α : Type u} (p1 p2 q : α → Bool)
    (hpt : ∀ a : α, b2n (p1 a) + b2n (p2 a) = b2n (q a)) :
    ∀ l : List α, l.countP p1 + l.countP p2 = l.countP q
  | [] => by simp
  | a :: l => by
      have ih := countP_add2_eq p1 p2 q hpt l
      have ha := hpt a
      simp only [countP_cons_b2n]
      omega

theorem countP_add3_eq {α : Type u} (p1 p2 p3 q : α → Bool)
    (hpt : ∀ a : α, b2n (p1 a) + b2n (p2 a) + b2n (p3 a) = b2n (q a)) :
    ∀ l : List α, l.countP p1 + l.countP p2 + l.countP p3 = l.countP q
  | [] => by simp
  | a :: l => by
      have ih := countP_add3_eq p1 p2 p3 q hpt l
      have ha := hpt a
      simp only [countP_cons_b2n]
      omega

theorem countP_add7_eq {α : Type u} (p1 p2 p3 p4 p5 p6 p7 q : α → Bool)
    (hpt : ∀ a : α, b2n (p1 a) + b2n (p2 a) + b2n (p3 a) + b2n (p4 a) +
      b2n (p5 a) + b2n (p6 a) + b2n (p7 a) = b2n (q a)) :
    ∀ l : List α,
      l.countP p1 + l.countP p2 + l.countP p3 + l.countP p4 +
        l.countP p5 + l.countP p6 + l.countP p7 = l.countP q
  | [] => by simp
  | a :: l => by
      have ih := countP_add7_eq p1 p2 p3 p4 p5 p6 p7 q hpt l
      have ha := hpt a
      simp only [countP_cons_b2n]
      omega

theorem crossEdges_congr {n m : Nat} (G : Multigraph n m) {A1 A2 B1 B2 : Fin n → Bool}
    (hA : ∀ x, A1 x = A2 x) (hB : ∀ x, B1 x = B2 x) :
    G.crossEdges A1 B1 = G.crossEdges A2 B2 := by
  unfold Multigraph.crossEdges Multigraph.crossesBetween
  apply countP_congr
  intro e _
  rw [hA (G.u e), hA (G.v e), hB (G.u e), hB (G.v e)]

theorem crossEdges_comm {n m : Nat} (G : Multigraph n m) (A B : Fin n → Bool) :
    G.crossEdges A B = G.crossEdges B A := by
  unfold Multigraph.crossEdges Multigraph.crossesBetween
  apply countP_congr
  intro e _
  cases A (G.u e) <;> cases A (G.v e) <;> cases B (G.u e) <;> cases B (G.v e) <;> rfl

theorem crossEdges_le_m {n m : Nat} (G : Multigraph n m) (A B : Fin n → Bool) :
    G.crossEdges A B ≤ m := by
  unfold Multigraph.crossEdges
  simpa [length_finRange] using countP_le_length (G.crossesBetween A B) (List.finRange m)

theorem crossesBetween_of_isLink {n m : Nat} {G : Multigraph n m} {A B : Fin n → Bool}
    {e : Fin m} {x y : Fin n} (h : G.isLink e x y) :
    G.crossesBetween A B e = ((A x && B y) || (B x && A y)) := by
  unfold Multigraph.crossesBetween
  cases h with
  | inl h => rw [h.1, h.2]
  | inr h =>
    rw [h.1, h.2]
    cases A x <;> cases A y <;> cases B x <;> cases B y <;> rfl

theorem crossEdges_pos_of_isLink {n m : Nat} {G : Multigraph n m} {A B : Fin n → Bool}
    {e : Fin m} {x y : Fin n} (hlink : G.isLink e x y)
    (hx : A x = true) (hy : B y = true) :
    1 ≤ G.crossEdges A B := by
  unfold Multigraph.crossEdges
  have hpos : 0 < (List.finRange m).countP (G.crossesBetween A B) := by
    rw [countP_pos_iff]
    refine ⟨e, mem_finRange e, ?_⟩
    rw [crossesBetween_of_isLink hlink, hx, hy]
    rfl
  omega

theorem crossEdges_le_of_subsets {n m : Nat} (G : Multigraph n m)
    {A1 A2 B1 B2 : Fin n → Bool}
    (hA : setSubset A1 A2) (hB : setSubset B1 B2) :
    G.crossEdges A1 B1 ≤ G.crossEdges A2 B2 := by
  unfold Multigraph.crossEdges
  apply countP_le_of_imp
  intro e he
  unfold Multigraph.crossesBetween at he ⊢
  cases Bool.or_eq_true_iff.mp he with
  | inl h =>
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [hA _ h1, hB _ h2]; rfl
  | inr h =>
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [hB _ h1, hA _ h2]; simp

theorem crosses_singleton_iff {n m : Nat} (G : Multigraph n m) (w : Fin n) (e : Fin m) :
    G.crosses (singleton w) e = true ↔ ∃ x : Fin n, x ≠ w ∧ G.isLink e w x := by
  unfold Multigraph.crosses singleton
  constructor
  · intro h
    cases hu : (G.u e == w) <;> cases hv : (G.v e == w)
    · simp [hu, hv] at h
    · have hvw : G.v e = w := beq_iff_eq.mp hv
      exact ⟨G.u e, ne_of_beq_eq_false hu, Or.inr ⟨rfl, hvw⟩⟩
    · have huw : G.u e = w := beq_iff_eq.mp hu
      exact ⟨G.v e, ne_of_beq_eq_false hv, Or.inl ⟨huw, rfl⟩⟩
    · simp [hu, hv] at h
  · intro ⟨x, hxw, hlink⟩
    change G.crosses (singleton w) e = true
    rw [crosses_of_isLink hlink, singleton_self, singleton_ne hxw]
    rfl

theorem crossesBetween_singleton_true_iff {n m : Nat} (G : Multigraph n m)
    {w : Fin n} {X : Fin n → Bool} (hXw : X w = false) (e : Fin m) :
    G.crossesBetween (singleton w) X e = true ↔
      ∃ x : Fin n, x ≠ w ∧ G.isLink e w x ∧ X x = true := by
  constructor
  · intro h
    unfold Multigraph.crossesBetween singleton at h
    cases Bool.or_eq_true_iff.mp h with
    | inl h1 =>
      have ⟨hu, hv⟩ := Bool.and_eq_true_iff.mp h1
      have huw : G.u e = w := beq_iff_eq.mp hu
      refine ⟨G.v e, ?_, Or.inl ⟨huw, rfl⟩, hv⟩
      intro heq; rw [heq, hXw] at hv; cases hv
    | inr h2 =>
      have ⟨hu, hv⟩ := Bool.and_eq_true_iff.mp h2
      have hvw : G.v e = w := beq_iff_eq.mp hv
      refine ⟨G.u e, ?_, Or.inr ⟨rfl, hvw⟩, hu⟩
      intro heq; rw [heq, hXw] at hu; cases hu
  · intro ⟨x, _, hlink, hXx⟩
    rw [crossesBetween_of_isLink hlink, singleton_self, hXx]
    rfl

theorem crossEdges_singleton_pos_of_neighbor {n m : Nat} {G : Multigraph n m}
    {w x : Fin n} {X : Fin n → Bool}
    (hx : IsNeighbor G w x) (hXx : X x = true) :
    1 ≤ G.crossEdges (singleton w) X := by
  have ⟨_, e, hlink⟩ := hx
  exact crossEdges_pos_of_isLink hlink (singleton_self w) hXx

theorem crossEdges_singleton_le_of_nb {n m : Nat} (G : Multigraph n m)
    {w : Fin n} {X Y : Fin n → Bool}
    (hXw : X w = false) (hYw : Y w = false)
    (hsub : ∀ x : Fin n, IsNeighbor G w x → X x = true → Y x = true) :
    G.crossEdges (singleton w) X ≤ G.crossEdges (singleton w) Y := by
  unfold Multigraph.crossEdges
  apply countP_le_of_imp
  intro e he
  have ⟨x, hxw, hlink, hXx⟩ := (crossesBetween_singleton_true_iff G hXw e).mp he
  exact (crossesBetween_singleton_true_iff G hYw e).mpr
    ⟨x, hxw, hlink, hsub x ⟨hxw, e, hlink⟩ hXx⟩

theorem crossEdges_singleton_eq_of_nb {n m : Nat} (G : Multigraph n m)
    {w : Fin n} {X Y : Fin n → Bool}
    (hXw : X w = false) (hYw : Y w = false)
    (heq : ∀ x : Fin n, IsNeighbor G w x → (X x = true ↔ Y x = true)) :
    G.crossEdges (singleton w) X = G.crossEdges (singleton w) Y :=
  Nat.le_antisymm
    (crossEdges_singleton_le_of_nb G hXw hYw (fun x hx h => (heq x hx).mp h))
    (crossEdges_singleton_le_of_nb G hYw hXw (fun x hx h => (heq x hx).mpr h))

theorem crossEdges_singleton_lt_of_nb {n m : Nat} (G : Multigraph n m)
    {w : Fin n} {X Y : Fin n → Bool}
    (hXw : X w = false) (hYw : Y w = false)
    (hsub : ∀ x : Fin n, IsNeighbor G w x → X x = true → Y x = true)
    (hstrict : ∃ v : Fin n, IsNeighbor G w v ∧ X v = false ∧ Y v = true) :
    G.crossEdges (singleton w) X < G.crossEdges (singleton w) Y := by
  have ⟨v, ⟨hvw, e, hlink⟩, hXv, hYv⟩ := hstrict
  unfold Multigraph.crossEdges
  apply countP_lt_of_imp_strict
  · intro e' he'
    have ⟨x, hxw, hl', hXx⟩ := (crossesBetween_singleton_true_iff G hXw e').mp he'
    exact (crossesBetween_singleton_true_iff G hYw e').mpr
      ⟨x, hxw, hl', hsub x ⟨hxw, e', hl'⟩ hXx⟩
  · refine ⟨e, mem_finRange e, ?_, ?_⟩
    · exact (crossesBetween_singleton_true_iff G hYw e).mpr ⟨v, hvw, hlink, hYv⟩
    · cases hXe : G.crossesBetween (singleton w) X e
      · rfl
      · exfalso
        have ⟨x, _, hl', hXx⟩ := (crossesBetween_singleton_true_iff G hXw e).mp hXe
        have hxv : x = v := isLink_other_eq hl' hlink hvw
        rw [hxv, hXv] at hXx
        cases hXx

theorem crossEdges_singleton_add_disj_nb {n m : Nat} (G : Multigraph n m)
    {w : Fin n} {A B : Fin n → Bool}
    (hAw : A w = false) (hBw : B w = false)
    (hdisj : ∀ x : Fin n, IsNeighbor G w x → ¬ (A x = true ∧ B x = true)) :
    G.crossEdges (singleton w) A + G.crossEdges (singleton w) B =
      G.crossEdges (singleton w) (setUnion A B) := by
  have hUw : setUnion A B w = false := by simp [setUnion, hAw, hBw]
  unfold Multigraph.crossEdges
  apply countP_add2_eq
  intro e
  cases hAe : G.crossesBetween (singleton w) A e
  · cases hBe : G.crossesBetween (singleton w) B e
    · cases hUe : G.crossesBetween (singleton w) (setUnion A B) e
      · rfl
      · exfalso
        have ⟨x, hxw, hlink, hUx⟩ := (crossesBetween_singleton_true_iff G hUw e).mp hUe
        cases Bool.or_eq_true_iff.mp hUx with
        | inl hAx =>
          have h := (crossesBetween_singleton_true_iff G hAw e).mpr ⟨x, hxw, hlink, hAx⟩
          rw [hAe] at h; cases h
        | inr hBx =>
          have h := (crossesBetween_singleton_true_iff G hBw e).mpr ⟨x, hxw, hlink, hBx⟩
          rw [hBe] at h; cases h
    · have ⟨x, hxw, hlink, hBx⟩ := (crossesBetween_singleton_true_iff G hBw e).mp hBe
      have hUe : G.crossesBetween (singleton w) (setUnion A B) e = true :=
        (crossesBetween_singleton_true_iff G hUw e).mpr ⟨x, hxw, hlink, by simp [setUnion, hBx]⟩
      rw [hUe]; rfl
  · have ⟨x, hxw, hlink, hAx⟩ := (crossesBetween_singleton_true_iff G hAw e).mp hAe
    have hBe : G.crossesBetween (singleton w) B e = false := by
      cases hB : G.crossesBetween (singleton w) B e
      · rfl
      · exfalso
        have ⟨y, _, hlink', hBy⟩ := (crossesBetween_singleton_true_iff G hBw e).mp hB
        have hyx : y = x := isLink_other_eq hlink' hlink hxw
        exact hdisj x ⟨hxw, e, hlink⟩ ⟨hAx, hyx ▸ hBy⟩
    have hUe : G.crossesBetween (singleton w) (setUnion A B) e = true :=
      (crossesBetween_singleton_true_iff G hUw e).mpr ⟨x, hxw, hlink, by simp [setUnion, hAx]⟩
    rw [hBe, hUe]; rfl

theorem crossEdges_singleton_add_diff {n m : Nat} (G : Multigraph n m)
    {w : Fin n} (A B : Fin n → Bool)
    (hAw : A w = false) :
    G.crossEdges (singleton w) (setInter A B) + G.crossEdges (singleton w) (setDiff A B) =
      G.crossEdges (singleton w) A := by
  have h1 := crossEdges_singleton_add_disj_nb G (w := w)
    (A := setInter A B) (B := setDiff A B)
    (by simp [setInter, hAw]) (by simp [setDiff, hAw])
    (fun x _ ⟨h1, h2⟩ => by
      have ⟨_, hBx⟩ := Bool.and_eq_true_iff.mp h1
      have ⟨_, hnb⟩ := Bool.and_eq_true_iff.mp h2
      simp [hBx] at hnb)
  rw [h1]
  apply crossEdges_congr G (fun _ => rfl)
  intro x
  unfold setUnion setInter setDiff
  cases A x <;> cases B x <;> rfl

theorem exists_outside_neighbor_of_crossEdges_lt {n m : Nat} (G : Multigraph n m)
    {w : Fin n} {X : Fin n → Bool}
    (hXw : X w = false)
    (hlt : G.crossEdges (singleton w) X < G.cutSize (singleton w)) :
    ∃ v : Fin n, IsNeighbor G w v ∧ X v = false := by
  apply Classical.byContradiction
  intro hno
  have hle : G.cutSize (singleton w) ≤ G.crossEdges (singleton w) X := by
    unfold Multigraph.cutSize Multigraph.crossEdges
    apply countP_le_of_imp
    intro e he
    have ⟨x, hxw, hlink⟩ := (crosses_singleton_iff G w e).mp he
    have hXx : X x = true := by
      cases hx : X x
      · exact absurd ⟨x, ⟨hxw, e, hlink⟩, hx⟩ hno
      · rfl
    exact (crossesBetween_singleton_true_iff G hXw e).mpr ⟨x, hxw, hlink, hXx⟩
  omega

theorem exists_neighbor_of_crossEdges_pos {n m : Nat} (G : Multigraph n m)
    {w : Fin n} {X : Fin n → Bool}
    (hXw : X w = false)
    (hpos : 1 ≤ G.crossEdges (singleton w) X) :
    ∃ x : Fin n, IsNeighbor G w x ∧ X x = true := by
  have hlt : 0 < (List.finRange m).countP (G.crossesBetween (singleton w) X) := by
    unfold Multigraph.crossEdges at hpos; omega
  have ⟨e, _, he⟩ := (countP_pos_iff _ _).mp hlt
  have ⟨x, hxw, hlink, hXx⟩ := (crossesBetween_singleton_true_iff G hXw e).mp he
  exact ⟨x, ⟨hxw, e, hlink⟩, hXx⟩

theorem cutSize_singleton_eq_sum_three_blocks {n m : Nat} (G : Multigraph n m)
    (w : Fin n) (P1 P2 P3 : Fin n → Bool)
    (h1w : P1 w = false) (h2w : P2 w = false) (h3w : P3 w = false)
    (h12 : ∀ x : Fin n, IsNeighbor G w x → ¬ (P1 x = true ∧ P2 x = true))
    (h13 : ∀ x : Fin n, IsNeighbor G w x → ¬ (P1 x = true ∧ P3 x = true))
    (h23 : ∀ x : Fin n, IsNeighbor G w x → ¬ (P2 x = true ∧ P3 x = true))
    (hcov : ∀ x : Fin n, IsNeighbor G w x → P1 x = true ∨ P2 x = true ∨ P3 x = true) :
    G.crossEdges (singleton w) P1 + G.crossEdges (singleton w) P2 +
      G.crossEdges (singleton w) P3 = G.cutSize (singleton w) := by
  unfold Multigraph.crossEdges Multigraph.cutSize
  apply countP_add3_eq
  intro e
  cases hce : G.crosses (singleton w) e
  · have h1 : G.crossesBetween (singleton w) P1 e = false := by
      cases h : G.crossesBetween (singleton w) P1 e
      · rfl
      · exfalso
        have ⟨x, hxw, hl, _⟩ := (crossesBetween_singleton_true_iff G h1w e).mp h
        have hc := (crosses_singleton_iff G w e).mpr ⟨x, hxw, hl⟩
        rw [hce] at hc; cases hc
    have h2 : G.crossesBetween (singleton w) P2 e = false := by
      cases h : G.crossesBetween (singleton w) P2 e
      · rfl
      · exfalso
        have ⟨x, hxw, hl, _⟩ := (crossesBetween_singleton_true_iff G h2w e).mp h
        have hc := (crosses_singleton_iff G w e).mpr ⟨x, hxw, hl⟩
        rw [hce] at hc; cases hc
    have h3 : G.crossesBetween (singleton w) P3 e = false := by
      cases h : G.crossesBetween (singleton w) P3 e
      · rfl
      · exfalso
        have ⟨x, hxw, hl, _⟩ := (crossesBetween_singleton_true_iff G h3w e).mp h
        have hc := (crosses_singleton_iff G w e).mpr ⟨x, hxw, hl⟩
        rw [hce] at hc; cases hc
    rw [h1, h2, h3]; rfl
  · have ⟨x, hxw, hlink⟩ := (crosses_singleton_iff G w e).mp hce
    have hxnb : IsNeighbor G w x := ⟨hxw, e, hlink⟩
    have hiff : ∀ P : Fin n → Bool, P w = false →
        (G.crossesBetween (singleton w) P e = true ↔ P x = true) := by
      intro P hPw
      constructor
      · intro h
        have ⟨y, _, hl', hPy⟩ := (crossesBetween_singleton_true_iff G hPw e).mp h
        have hyx : y = x := isLink_other_eq hl' hlink hxw
        exact hyx ▸ hPy
      · intro hPx
        exact (crossesBetween_singleton_true_iff G hPw e).mpr ⟨x, hxw, hlink, hPx⟩
    have hb : ∀ P : Fin n → Bool, P w = false →
        G.crossesBetween (singleton w) P e = P x := by
      intro P hPw
      cases h1 : G.crossesBetween (singleton w) P e <;> cases h2 : P x
      · rfl
      · have := (hiff P hPw).mpr h2; rw [h1] at this; cases this
      · have := (hiff P hPw).mp h1; rw [h2] at this; cases this
      · rfl
    rw [hb P1 h1w, hb P2 h2w, hb P3 h3w]
    rcases hcov x hxnb with hp1 | hp2 | hp3
    · have hp2 : P2 x = false := by
        cases h : P2 x
        · rfl
        · exact absurd ⟨hp1, h⟩ (h12 x hxnb)
      have hp3 : P3 x = false := by
        cases h : P3 x
        · rfl
        · exact absurd ⟨hp1, h⟩ (h13 x hxnb)
      rw [hp1, hp2, hp3]; rfl
    · have hp1 : P1 x = false := by
        cases h : P1 x
        · rfl
        · exact absurd ⟨h, hp2⟩ (h12 x hxnb)
      have hp3 : P3 x = false := by
        cases h : P3 x
        · rfl
        · exact absurd ⟨hp2, h⟩ (h23 x hxnb)
      rw [hp1, hp2, hp3]; rfl
    · have hp1 : P1 x = false := by
        cases h : P1 x
        · rfl
        · exact absurd ⟨h, hp3⟩ (h13 x hxnb)
      have hp2 : P2 x = false := by
        cases h : P2 x
        · rfl
        · exact absurd ⟨h, hp3⟩ (h23 x hxnb)
      rw [hp1, hp2, hp3]; rfl

theorem crossEdges_add3_le_cutSize {n m : Nat} (G : Multigraph n m)
    (T C1 C2 C3 : Fin n → Bool)
    (h1 : ∀ x, T x = true → C1 x = false)
    (h2 : ∀ x, T x = true → C2 x = false)
    (h3 : ∀ x, T x = true → C3 x = false)
    (h12 : ∀ x, C1 x = true → C2 x = false)
    (h13 : ∀ x, C1 x = true → C3 x = false)
    (h23 : ∀ x, C2 x = true → C3 x = false) :
    G.crossEdges T C1 + G.crossEdges T C2 + G.crossEdges T C3 ≤ G.cutSize T := by
  unfold Multigraph.crossEdges Multigraph.cutSize
  apply countP_add3_le
  intro e
  unfold Multigraph.crossesBetween Multigraph.crosses b2n
  have h1u := h1 (G.u e); have h1v := h1 (G.v e)
  have h2u := h2 (G.u e); have h2v := h2 (G.v e)
  have h3u := h3 (G.u e); have h3v := h3 (G.v e)
  have h12u := h12 (G.u e); have h12v := h12 (G.v e)
  have h13u := h13 (G.u e); have h13v := h13 (G.v e)
  have h23u := h23 (G.u e); have h23v := h23 (G.v e)
  cases htu : T (G.u e) <;> cases htv : T (G.v e)
  · simp
  · cases hc1 : C1 (G.u e) <;> cases hc2 : C2 (G.u e) <;> cases hc3 : C3 (G.u e) <;>
      simp_all <;> omega
  · cases hc1 : C1 (G.v e) <;> cases hc2 : C2 (G.v e) <;> cases hc3 : C3 (G.v e) <;>
      simp_all <;> omega
  · simp_all

theorem score_le_bound {n m : Nat} (G : Multigraph n m) (w : Fin n) (X : Fin n → Bool) :
    score G w X ≤ (n + 1) * m + n := by
  unfold score
  have h1 : (n + 1) * G.crossEdges (singleton w) X ≤ (n + 1) * m :=
    Nat.mul_le_mul_left (n + 1) (crossEdges_le_m G (singleton w) X)
  have h2 : setCard X ≤ n := setCard_le_n X
  omega

theorem crossEdges_le_of_score_le {n m : Nat} {G : Multigraph n m} {w : Fin n}
    {X Y : Fin n → Bool} (h : score G w X ≤ score G w Y) :
    G.crossEdges (singleton w) X ≤ G.crossEdges (singleton w) Y := by
  unfold score at h
  cases Nat.lt_or_ge (G.crossEdges (singleton w) Y) (G.crossEdges (singleton w) X) with
  | inr hle => exact hle
  | inl hgt =>
    exfalso
    have hmul : (n + 1) * (G.crossEdges (singleton w) Y + 1) ≤
        (n + 1) * G.crossEdges (singleton w) X :=
      Nat.mul_le_mul_left (n + 1) hgt
    rw [Nat.mul_succ] at hmul
    have hcY : setCard Y ≤ n := setCard_le_n Y
    omega

theorem score_lt_of_strict_subset {n m : Nat} {G : Multigraph n m} {w : Fin n}
    {X Y : Fin n → Bool}
    (hdeg : G.crossEdges (singleton w) X ≤ G.crossEdges (singleton w) Y)
    (hsub : setSubset X Y)
    (hstrict : ∃ v : Fin n, Y v = true ∧ X v = false) :
    score G w X < score G w Y := by
  unfold score
  have hmul : (n + 1) * G.crossEdges (singleton w) X ≤ (n + 1) * G.crossEdges (singleton w) Y :=
    Nat.mul_le_mul_left (n + 1) hdeg
  have hlt : setCard X < setCard Y := setCard_lt hsub hstrict
  omega

/-! ## 3. Core Combinatorial Lemmas (Lemmas 0–8) -/

/-- Lemma 0: `EdgeCritical` at `L ≥ 2` rules out all bridges (in particular `NoBridgeAt G w`). -/
theorem noBridgeAt_of_edgeCritical {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n)
    (hL : 2 ≤ L)
    (hconn : TermEdgeConnAtLeast G S L)
    (hcrit : EdgeCritical G S L) :
    NoBridgeAt G w := by
  intro Y _ _ hY1
  have hnotCut : ¬ IsTerminalCut S Y := by
    intro hcut
    have hge := hconn Y hcut
    omega
  have hYside : (∀ s : Fin n, S s = true → Y s = false) ∨
      (∀ s : Fin n, S s = true → Y s = true) := by
    cases Classical.em (∃ s : Fin n, S s = true ∧ Y s = true) with
    | inl h1 =>
      right
      intro t ht
      cases hYt : Y t
      · exact absurd ⟨h1, ⟨t, ht, hYt⟩⟩ hnotCut
      · rfl
    | inr h1 =>
      left
      intro s hs
      cases hYs : Y s
      · rfl
      · exact absurd ⟨s, hs, hYs⟩ h1
  have ⟨Y', hY'1, hY'S⟩ : ∃ Y' : Fin n → Bool,
      G.cutSize Y' = 1 ∧ ∀ s : Fin n, S s = true → Y' s = false := by
    cases hYside with
    | inl h => exact ⟨Y, hY1, h⟩
    | inr h =>
      refine ⟨setCompl Y, by rw [cutSize_compl]; exact hY1, ?_⟩
      intro s hs
      simp [setCompl, h s hs]
  have hpos : 0 < (List.finRange m).countP (G.crosses Y') := by
    unfold Multigraph.cutSize at hY'1; omega
  have ⟨e0, _, he0⟩ := (countP_pos_iff (G.crosses Y') (List.finRange m)).mp hpos
  have ⟨a, b, hlink, hY'a, hY'b⟩ : ∃ a b : Fin n,
      G.isLink e0 a b ∧ Y' a = true ∧ Y' b = false := by
    unfold Multigraph.crosses at he0
    cases hu : Y' (G.u e0) <;> cases hv : Y' (G.v e0)
    · simp [hu, hv] at he0
    · exact ⟨G.v e0, G.u e0, Or.inr ⟨rfl, rfl⟩, hv, hu⟩
    · exact ⟨G.u e0, G.v e0, Or.inl ⟨rfl, rfl⟩, hu, hv⟩
    · simp [hu, hv] at he0
  have ⟨X, hXcut, hXe0, hXd⟩ := hcrit e0
  have hXab : (X a != X b) = true := by
    rwa [crosses_of_isLink hlink] at hXe0
  have ⟨X', hX'cut, hX'd, hX'a, hX'b⟩ : ∃ X' : Fin n → Bool,
      IsTerminalCut S X' ∧ G.cutSize X' = L ∧ X' a = true ∧ X' b = false := by
    cases hXa : X a <;> cases hXb : X b
    · simp [hXa, hXb] at hXab
    · exact ⟨setCompl X, (isTerminalCut_compl S X).mpr hXcut,
        by rw [cutSize_compl]; exact hXd,
        by simp [setCompl, hXa], by simp [setCompl, hXb]⟩
    · exact ⟨X, hXcut, hXd, hXa, hXb⟩
    · simp [hXa, hXb] at hXab
  have hdiffCut : IsTerminalCut S (setDiff X' Y') := by
    have ⟨⟨s, hs, hXs⟩, ⟨t, ht, hXt⟩⟩ := hX'cut
    exact ⟨⟨s, hs, by simp [setDiff, hXs, hY'S s hs]⟩,
           ⟨t, ht, by simp [setDiff, hXt, hY'S t ht]⟩⟩
  have hdiffGe : L ≤ G.cutSize (setDiff X' Y') := hconn _ hdiffCut
  have hcross : 1 ≤ G.crossEdges (setInter X' Y') (setCompl (setUnion X' Y')) :=
    crossEdges_pos_of_isLink hlink
      (by simp [setInter, hX'a, hY'a])
      (by simp [setCompl, setUnion, hX'b, hY'b])
  have hposimod := cut_posimodularity G X' Y'
  omega

/-- Lemma 1: Degree bound for every valid cut shore `X`. -/
theorem valid_deg_bound {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (X : Fin n → Bool)
    (hwS : S w = false)
    (hconn : TermEdgeConnAtLeast G S L)
    (hval : Valid S w X) :
    L + 2 * G.crossEdges (singleton w) X ≤ G.cutSize (singleton w) + G.cutSize X := by
  have ⟨hXw, ⟨s, hs, hXs⟩, ⟨t, ht, hXt⟩⟩ := hval
  let X' : Fin n → Bool := setUnion X (singleton w)
  have htw : t ≠ w := fun h => by rw [h, hwS] at ht; cases ht
  have hX'cut : IsTerminalCut S X' :=
    ⟨⟨s, hs, by simp [X', setUnion, hXs]⟩,
     ⟨t, ht, by simp [X', setUnion, hXt, singleton_ne htw]⟩⟩
  have hX'ge : L ≤ G.cutSize X' := hconn X' hX'cut
  have hInter : ∀ v : Fin n, setInter X' (singleton w) v = singleton w v := by
    intro v
    unfold X' setInter setUnion singleton
    cases X v <;> cases (v == w) <;> rfl
  have hDiff : ∀ v : Fin n, setDiff X' (singleton w) v = X v := by
    intro v
    unfold X' setDiff setUnion singleton
    cases hvw : (v == w)
    · cases X v <;> rfl
    · have hveq : v = w := beq_iff_eq.mp hvw
      rw [hveq, hXw]; rfl
  have hpart := cut_partition_add G X' (singleton w)
  rw [cutSize_congr G hInter, cutSize_congr G hDiff,
      crossEdges_congr G hInter hDiff] at hpart
  omega

theorem dangerous_deg_bound {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (X : Fin n → Bool)
    (hwS : S w = false)
    (hconn : TermEdgeConnAtLeast G S L)
    (hX : Dangerous G S L w X) :
    2 * G.crossEdges (singleton w) X ≤ G.cutSize (singleton w) + 1 := by
  have h := valid_deg_bound G S L w X hwS hconn hX.1
  have hle := hX.2
  omega

theorem dangerous_exists_outside_neighbor {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (X : Fin n → Bool)
    (hwS : S w = false)
    (hconn : TermEdgeConnAtLeast G S L)
    (hdeg : 4 ≤ G.cutSize (singleton w))
    (hX : Dangerous G S L w X) :
    ∃ v : Fin n, IsNeighbor G w v ∧ X v = false := by
  have hbd := dangerous_deg_bound G S L w X hwS hconn hX
  exact exists_outside_neighbor_of_crossEdges_lt G hX.1.1 (by omega)

/-- Lemma 2(1): Under the contradiction hypothesis, every pair of distinct neighbors of `w`
lies in some dangerous set. -/
theorem no_admissible_pair_covers_neighbors {n m : Nat} {G : Multigraph n m}
    {S : Fin n → Bool} {L : Nat} {w : Fin n}
    (hno : ∀ (e1 e2 : Fin m) (x y : Fin n),
      e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ w → y ≠ w →
      ∃ X : Fin n → Bool, Dangerous G S L w X ∧ X x = true ∧ X y = true)
    {x y : Fin n} (hx : IsNeighbor G w x) (hy : IsNeighbor G w y) (hxy : x ≠ y) :
    ∃ X : Fin n → Bool, Dangerous G S L w X ∧ X x = true ∧ X y = true := by
  have ⟨hxw, e1, hl1⟩ := hx
  have ⟨hyw, e2, hl2⟩ := hy
  have hne : e1 ≠ e2 := by
    intro heq
    subst heq
    exact hxy (isLink_other_eq hl1 hl2 hyw)
  exact hno e1 e2 x y hne hl1 hl2 hxw hyw

theorem exists_two_crosses_singleton {n m : Nat} (G : Multigraph n m) (w : Fin n)
    (h2 : 2 ≤ G.cutSize (singleton w)) :
    ∃ e1 e2 : Fin m, e1 ≠ e2 ∧
      G.crosses (singleton w) e1 = true ∧ G.crosses (singleton w) e2 = true := by
  have hpos1 : 0 < (List.finRange m).countP (G.crosses (singleton w)) := by
    unfold Multigraph.cutSize at h2; omega
  have ⟨e1, _, he1⟩ := (countP_pos_iff _ _).mp hpos1
  have hrem := countP_remove_one (G.crosses (singleton w)) (noDup_finRange m) (mem_finRange e1)
  rw [he1] at hrem
  unfold b2n at hrem
  change (List.finRange m).countP (fun e => (e != e1) && G.crosses (singleton w) e) + 1 =
    G.cutSize (singleton w) at hrem
  have hpos2 : 0 < (List.finRange m).countP (fun e => (e != e1) && G.crosses (singleton w) e) := by
    omega
  have ⟨e2, _, he2⟩ := (countP_pos_iff _ _).mp hpos2
  have ⟨hne_b, hc2⟩ := Bool.and_eq_true_iff.mp he2
  have hne : e1 ≠ e2 := by
    intro heq; subst heq; simp at hne_b
  exact ⟨e1, e2, hne, he1, hc2⟩

/-- Lemma 2(2): Under the contradiction hypothesis, `w` has at least 3 distinct neighbors,
and there is a dangerous set with `d(w, X) ≥ 2`. -/
theorem exists_three_neighbors {n m : Nat} {G : Multigraph n m}
    {S : Fin n → Bool} {L : Nat} {w : Fin n}
    (hwS : S w = false)
    (hconn : TermEdgeConnAtLeast G S L)
    (hdeg : 4 ≤ G.cutSize (singleton w))
    (hno : ∀ (e1 e2 : Fin m) (x y : Fin n),
      e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ w → y ≠ w →
      ∃ X : Fin n → Bool, Dangerous G S L w X ∧ X x = true ∧ X y = true) :
    (∃ x y z : Fin n,
      IsNeighbor G w x ∧ IsNeighbor G w y ∧ IsNeighbor G w z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
    (∃ X : Fin n → Bool, Dangerous G S L w X ∧ 2 ≤ G.crossEdges (singleton w) X) := by
  have ⟨e1, e2, hne12, hc1, hc2⟩ := exists_two_crosses_singleton G w (by omega)
  have ⟨x, hxw, hl1⟩ := (crosses_singleton_iff G w e1).mp hc1
  have hxnb : IsNeighbor G w x := ⟨hxw, e1, hl1⟩
  have ⟨y, hynb, hyx⟩ : ∃ y : Fin n, IsNeighbor G w y ∧ y ≠ x := by
    apply Classical.byContradiction
    intro hnoy
    have ⟨x', hx'w, hl2⟩ := (crosses_singleton_iff G w e2).mp hc2
    have hx'eq : x' = x := by
      apply Classical.byContradiction
      intro hne
      exact hnoy ⟨x', ⟨hx'w, e2, hl2⟩, hne⟩
    rw [hx'eq] at hl2
    have ⟨X, hX, hXx, _⟩ := hno e1 e2 x x hne12 hl1 hl2 hxw hxw
    have ⟨v, hvnb, hXv⟩ := dangerous_exists_outside_neighbor G S L w X hwS hconn hdeg hX
    have hvx : v = x := by
      apply Classical.byContradiction
      intro hne
      exact hnoy ⟨v, hvnb, hne⟩
    rw [hvx, hXx] at hXv
    cases hXv
  have hxy : x ≠ y := fun h => hyx h.symm
  have ⟨X, hX, hXx, hXy⟩ := no_admissible_pair_covers_neighbors hno hxnb hynb hxy
  have ⟨z, hznb, hXz⟩ := dangerous_exists_outside_neighbor G S L w X hwS hconn hdeg hX
  have hxz : x ≠ z := fun h => by rw [h, hXz] at hXx; cases hXx
  have hyz : y ≠ z := fun h => by rw [h, hXz] at hXy; cases hXy
  have hdegX : 2 ≤ G.crossEdges (singleton w) X := by
    have h1 : 1 ≤ G.crossEdges (singleton w) (singleton x) :=
      crossEdges_singleton_pos_of_neighbor hxnb (singleton_self x)
    have h2 : 1 ≤ G.crossEdges (singleton w) (singleton y) :=
      crossEdges_singleton_pos_of_neighbor hynb (singleton_self y)
    have hadd := crossEdges_singleton_add_disj_nb G (w := w)
      (A := singleton x) (B := singleton y)
      (singleton_ne hxw.symm) (singleton_ne hynb.1.symm)
      (fun u _ ⟨hux, huy⟩ => hxy (((singleton_eq_true_iff x u).mp hux).symm.trans
        ((singleton_eq_true_iff y u).mp huy)))
    have hle : G.crossEdges (singleton w) (setUnion (singleton x) (singleton y)) ≤
        G.crossEdges (singleton w) X :=
      crossEdges_le_of_subsets G (fun _ h => h) (fun u hu => by
        cases Bool.or_eq_true_iff.mp hu with
        | inl hux => rw [(singleton_eq_true_iff x u).mp hux]; exact hXx
        | inr huy => rw [(singleton_eq_true_iff y u).mp huy]; exact hXy)
    omega
  exact ⟨⟨x, y, z, hxnb, hynb, hznb, hxy, hxz, hyz⟩, ⟨X, hX, hdegX⟩⟩

/-- Lemma 3(1): Tight + Dangerous uncrossing across a shared neighbor of `w`. -/
theorem tight_dangerous_uncross {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (T B : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L)
    (hT : Tight G S L w T)
    (hB : Dangerous G S L w B)
    (hshared : ∃ x : Fin n, IsNeighbor G w x ∧ T x = true ∧ B x = true) :
    Dangerous G S L w (setUnion T B) ∧
    Dangerous G S L w (setInter T B) ∧
    (G.cutSize B = L → Tight G S L w (setUnion T B) ∧ Tight G S L w (setInter T B)) := by
  have ⟨⟨hTw, hTcut⟩, hTd⟩ := hT
  have ⟨⟨hBw, hBcut⟩, hBd⟩ := hB
  have ⟨x, ⟨_, e, hlink⟩, hTx, hBx⟩ := hshared
  cases terminal_cut_uncrossing S T B hTcut hBcut with
  | inl hIU =>
    have ⟨hIcut, hUcut⟩ := hIU
    have hIge : L ≤ G.cutSize (setInter T B) := hconn _ hIcut
    have hUge : L ≤ G.cutSize (setUnion T B) := hconn _ hUcut
    have hsub := cut_submodularity G T B
    have hUw : setUnion T B w = false := by simp [setUnion, hTw, hBw]
    have hIw : setInter T B w = false := by simp [setInter, hTw, hBw]
    refine ⟨⟨⟨hUw, hUcut⟩, by omega⟩, ⟨⟨hIw, hIcut⟩, by omega⟩, ?_⟩
    intro hBeq
    exact ⟨⟨⟨hUw, hUcut⟩, by omega⟩, ⟨⟨hIw, hIcut⟩, by omega⟩⟩
  | inr hDiff =>
    exfalso
    have ⟨hABcut, hBAcut⟩ := hDiff
    have hABge : L ≤ G.cutSize (setDiff T B) := hconn _ hABcut
    have hBAge : L ≤ G.cutSize (setDiff B T) := hconn _ hBAcut
    have hcross : 1 ≤ G.crossEdges (setInter T B) (setCompl (setUnion T B)) :=
      crossEdges_pos_of_isLink (isLink_symm hlink)
        (by simp [setInter, hTx, hBx])
        (by simp [setCompl, setUnion, hTw, hBw])
    have hpos := cut_posimodularity G T B
    omega

/-- Lemma 3(2): Every vertex lying in a tight set lies in a maximal tight set. -/
theorem exists_maxTight_of_tight {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w x : Fin n)
    (hex : ∃ T : Fin n → Bool, Tight G S L w T ∧ T x = true) :
    ∃ T : Fin n → Bool, MaxTight G S L w T ∧ T x = true := by
  have ⟨T, ⟨hT, hTx⟩, hmax⟩ := exists_max_of_bounded
    (fun T : Fin n → Bool => Tight G S L w T ∧ T x = true)
    setCard n (fun T _ => setCard_le_n T) hex
  refine ⟨T, ⟨hT, ?_⟩, hTx⟩
  intro T' hT' hsub v hT'v
  cases hTv : T v
  · exfalso
    have hle : setCard T' ≤ setCard T := hmax T' ⟨hT', hsub x hTx⟩
    have hlt : setCard T < setCard T' := setCard_lt hsub ⟨v, hT'v, hTv⟩
    omega
  · rfl

/-- Lemma 3(3): A maximal tight set absorbs any tight set sharing a neighbor of `w` with it. -/
theorem maxTight_absorbs_tight {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (T T' : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L)
    (hT : MaxTight G S L w T)
    (hT' : Tight G S L w T')
    (hshared : ∃ x : Fin n, IsNeighbor G w x ∧ T x = true ∧ T' x = true) :
    setSubset T' T := by
  have hB : Dangerous G S L w T' := ⟨hT'.1, by have := hT'.2; omega⟩
  have hU : Tight G S L w (setUnion T T') :=
    ((tight_dangerous_uncross G S L w T T' hconn hT.1 hB hshared).2.2 hT'.2).1
  have hsub1 : setSubset T (setUnion T T') := fun z hz => by simp [setUnion, hz]
  have hsub2 : setSubset (setUnion T T') T := hT.2 (setUnion T T') hU hsub1
  intro z hz
  exact hsub2 z (by simp [setUnion, hz])

/-- Lemma 3(4): The set differences of distinct maximal tight sets both separate `S`. -/
theorem maxTight_diff_isTerminalCut {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (T1 T2 : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L)
    (hT1 : MaxTight G S L w T1)
    (hT2 : MaxTight G S L w T2)
    (hdiff : ∃ x : Fin n, T1 x = false ∧ T2 x = true) :
    IsTerminalCut S (setDiff T1 T2) ∧ IsTerminalCut S (setDiff T2 T1) := by
  cases terminal_cut_uncrossing S T1 T2 hT1.1.1.2 hT2.1.1.2 with
  | inl hIU =>
    exfalso
    have ⟨hIcut, hUcut⟩ := hIU
    have hIge : L ≤ G.cutSize (setInter T1 T2) := hconn _ hIcut
    have hUge : L ≤ G.cutSize (setUnion T1 T2) := hconn _ hUcut
    have hsub := cut_submodularity G T1 T2
    have hT1d := hT1.1.2
    have hT2d := hT2.1.2
    have hUtight : Tight G S L w (setUnion T1 T2) :=
      ⟨⟨by simp [setUnion, hT1.1.1.1, hT2.1.1.1], hUcut⟩, by omega⟩
    have hsub1 : setSubset T1 (setUnion T1 T2) := fun z hz => by simp [setUnion, hz]
    have hsub2 : setSubset (setUnion T1 T2) T1 := hT1.2 _ hUtight hsub1
    have ⟨x, hx1, hx2⟩ := hdiff
    have hx1' := hsub2 x (by simp [setUnion, hx2])
    rw [hx1] at hx1'
    cases hx1'
  | inr hD => exact hD

/-- Lemma 4: Master uncrossing dichotomy `(D2) ∨ (U2)` for dangerous sets whose union is not dangerous. -/
theorem dangerous_uncross_dichotomy {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (A B : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L)
    (hA : Dangerous G S L w A)
    (hB : Dangerous G S L w B)
    (hnotU : ¬ Dangerous G S L w (setUnion A B))
    (hshared : ∃ x : Fin n, IsNeighbor G w x ∧ A x = true ∧ B x = true) :
    (G.cutSize A = L + 1 ∧ G.cutSize B = L + 1 ∧
      Tight G S L w (setDiff A B) ∧ Tight G S L w (setDiff B A) ∧
      G.crossEdges (setInter A B) (setCompl (setUnion A B)) = 1 ∧
      G.crossEdges (singleton w) (setInter A B) = 1)
    ∨
    (G.cutSize A = L + 1 ∧ G.cutSize B = L + 1 ∧
      Tight G S L w (setInter A B) ∧
      G.cutSize (setUnion A B) = L + 2 ∧
      G.crossEdges (setDiff A B) (setDiff B A) = 0) := by
  have ⟨⟨hAw, hAcut⟩, hAd⟩ := hA
  have ⟨⟨hBw, hBcut⟩, hBd⟩ := hB
  have ⟨x, ⟨_, e, hlink⟩, hAx, hBx⟩ := hshared
  cases terminal_cut_uncrossing S A B hAcut hBcut with
  | inl hIU =>
    right
    have ⟨hIcut, hUcut⟩ := hIU
    have hIge : L ≤ G.cutSize (setInter A B) := hconn _ hIcut
    have hUge : L + 2 ≤ G.cutSize (setUnion A B) := by
      apply Classical.byContradiction
      intro hlt
      exact hnotU ⟨⟨by simp [setUnion, hAw, hBw], hUcut⟩, by omega⟩
    have hsub := cut_submodularity G A B
    exact ⟨by omega, by omega,
      ⟨⟨by simp [setInter, hAw, hBw], hIcut⟩, by omega⟩,
      by omega, by omega⟩
  | inr hDiff =>
    left
    have ⟨hABcut, hBAcut⟩ := hDiff
    have hABge : L ≤ G.cutSize (setDiff A B) := hconn _ hABcut
    have hBAge : L ≤ G.cutSize (setDiff B A) := hconn _ hBAcut
    have h1 : 1 ≤ G.crossEdges (singleton w) (setInter A B) :=
      crossEdges_pos_of_isLink hlink (singleton_self w) (by simp [setInter, hAx, hBx])
    have h2 : G.crossEdges (singleton w) (setInter A B) ≤
        G.crossEdges (setInter A B) (setCompl (setUnion A B)) := by
      rw [crossEdges_comm G (singleton w) (setInter A B)]
      apply crossEdges_le_of_subsets G (fun _ h => h)
      intro z hz
      have hzw : z = w := (singleton_eq_true_iff w z).mp hz
      subst hzw
      simp [setCompl, setUnion, hAw, hBw]
    have hpos := cut_posimodularity G A B
    exact ⟨by omega, by omega,
      ⟨⟨by simp [setDiff, hAw], hABcut⟩, by omega⟩,
      ⟨⟨by simp [setDiff, hBw], hBAcut⟩, by omega⟩,
      by omega, by omega⟩

/-- Lemma 5: Even-`L` parity kill ruling out `(U2)` when both differences separate `S`. -/
theorem even_no_u2_of_terminal_diffs {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (T A B : Fin n → Bool)
    (heven : L % 2 = 0)
    (hconn : TermEdgeConnAtLeast G S L)
    (hT : Tight G S L w T)
    (hTw : 1 ≤ G.crossEdges (singleton w) T)
    (hA : Dangerous G S L w A) (hB : Dangerous G S L w B)
    (hTA : setSubset T A) (hTB : setSubset T B)
    (hAB : ∀ x : Fin n, setInter A B x = T x)
    (hcutA : IsTerminalCut S (setDiff A T))
    (hcutB : IsTerminalCut S (setDiff B T)) :
    False := by
  have hAT_eq : ∀ x : Fin n, setInter A T x = T x := by
    intro x
    cases hTx : T x
    · simp [setInter, hTx]
    · simp [setInter, hTx, hTA x hTx]
  have hBT_eq : ∀ x : Fin n, setInter B T x = T x := by
    intro x
    cases hTx : T x
    · simp [setInter, hTx]
    · simp [setInter, hTx, hTB x hTx]
  have hpartA := cut_partition_add G A T
  rw [cutSize_congr G hAT_eq, crossEdges_congr G hAT_eq (fun _ => rfl)] at hpartA
  have hpartB := cut_partition_add G B T
  rw [cutSize_congr G hBT_eq, crossEdges_congr G hBT_eq (fun _ => rfl)] at hpartB
  have hTd := hT.2
  have hAd := hA.2
  have hBd := hB.2
  have hAge : L ≤ G.cutSize (setDiff A T) := hconn _ hcutA
  have hBge : L ≤ G.cutSize (setDiff B T) := hconn _ hcutB
  have hLA : L ≤ 2 * G.crossEdges T (setDiff A T) := by omega
  have hLB : L ≤ 2 * G.crossEdges T (setDiff B T) := by omega
  have hsum : G.crossEdges T (setDiff A T) + G.crossEdges T (setDiff B T) +
      G.crossEdges T (singleton w) ≤ G.cutSize T := by
    apply crossEdges_add3_le_cutSize G T (setDiff A T) (setDiff B T) (singleton w)
    · intro x hx; simp [setDiff, hx]
    · intro x hx; simp [setDiff, hx]
    · intro x hx
      cases hxw : singleton w x
      · rfl
      · exfalso
        have h := (singleton_eq_true_iff w x).mp hxw
        rw [h, hT.1.1] at hx; cases hx
    · intro x hx
      have ⟨hAx, hTx⟩ := Bool.and_eq_true_iff.mp hx
      have hABx := hAB x
      unfold setInter at hABx
      cases hBx : B x
      · simp [setDiff, hBx]
      · exfalso
        rw [hAx, hBx] at hABx
        simp at hABx
        simp [hABx] at hTx
    · intro x hx
      have ⟨hAx, _⟩ := Bool.and_eq_true_iff.mp hx
      cases hxw : singleton w x
      · rfl
      · exfalso
        have h := (singleton_eq_true_iff w x).mp hxw
        rw [h, hA.1.1] at hAx; cases hAx
    · intro x hx
      have ⟨hBx, _⟩ := Bool.and_eq_true_iff.mp hx
      cases hxw : singleton w x
      · rfl
      · exfalso
        have h := (singleton_eq_true_iff w x).mp hxw
        rw [h, hB.1.1] at hBx; cases hBx
  rw [crossEdges_comm G T (singleton w)] at hsum
  omega

/-- Corollary 5.1: At even `L`, two dangerous extensions of a maximal tight block `T`
by other maximal tight blocks `TA, TB` must satisfy `(D2)` whenever `A ∪ B` is not dangerous. -/
theorem even_forces_d2_of_tight_blocks {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (T TA TB A B : Fin n → Bool)
    (heven : L % 2 = 0)
    (hconn : TermEdgeConnAtLeast G S L)
    (hT : MaxTight G S L w T)
    (hTA_mt : MaxTight G S L w TA)
    (hTB_mt : MaxTight G S L w TB)
    (hTnb : ∃ x : Fin n, IsNeighbor G w x ∧ T x = true)
    (hTAdiff : ∃ x : Fin n, T x = false ∧ TA x = true)
    (hTBdiff : ∃ x : Fin n, T x = false ∧ TB x = true)
    (hA : Dangerous G S L w A) (hB : Dangerous G S L w B)
    (hT_A : setSubset T A) (hTA_A : setSubset TA A)
    (hT_B : setSubset T B) (hTB_B : setSubset TB B)
    (hnotU : ¬ Dangerous G S L w (setUnion A B)) :
    G.cutSize A = L + 1 ∧ G.cutSize B = L + 1 ∧
      Tight G S L w (setDiff A B) ∧ Tight G S L w (setDiff B A) ∧
      G.crossEdges (setInter A B) (setCompl (setUnion A B)) = 1 ∧
      G.crossEdges (singleton w) (setInter A B) = 1 := by
  have ⟨x0, hx0_nb, hx0_T⟩ := hTnb
  cases dangerous_uncross_dichotomy G S L w A B hconn hA hB hnotU
      ⟨x0, hx0_nb, hT_A x0 hx0_T, hT_B x0 hx0_T⟩ with
  | inl hD2 => exact hD2
  | inr hU2 =>
    exfalso
    have hI_tight : Tight G S L w (setInter A B) := hU2.2.2.1
    have hT_I : setSubset T (setInter A B) := fun z hz => by
      simp [setInter, hT_A z hz, hT_B z hz]
    have hI_T : setSubset (setInter A B) T := hT.2 _ hI_tight hT_I
    have hAB : ∀ z : Fin n, setInter A B z = T z := by
      intro z
      cases h1 : setInter A B z <;> cases h2 : T z
      · rfl
      · have h := hT_I z h2; rw [h1] at h; cases h
      · have h := hI_T z h1; rw [h2] at h; cases h
      · rfl
    have ⟨s0, hs0, hTs0⟩ := hT.1.1.2.1
    have ⟨⟨sA, hsA, hTA_sA⟩, _⟩ :=
      (maxTight_diff_isTerminalCut G S L w T TA hconn hT hTA_mt hTAdiff).2
    have ⟨hTAsA, hnotTsA⟩ := Bool.and_eq_true_iff.mp hTA_sA
    have hcutA : IsTerminalCut S (setDiff A T) :=
      ⟨⟨sA, hsA, by simp [setDiff, hTA_A sA hTAsA, hnotTsA]⟩,
       ⟨s0, hs0, by simp [setDiff, hTs0]⟩⟩
    have ⟨⟨sB, hsB, hTB_sB⟩, _⟩ :=
      (maxTight_diff_isTerminalCut G S L w T TB hconn hT hTB_mt hTBdiff).2
    have ⟨hTBsB, hnotTsB⟩ := Bool.and_eq_true_iff.mp hTB_sB
    have hcutB : IsTerminalCut S (setDiff B T) :=
      ⟨⟨sB, hsB, by simp [setDiff, hTB_B sB hTBsB, hnotTsB]⟩,
       ⟨s0, hs0, by simp [setDiff, hTs0]⟩⟩
    have hTw : 1 ≤ G.crossEdges (singleton w) T :=
      crossEdges_singleton_pos_of_neighbor hx0_nb hx0_T
    exact even_no_u2_of_terminal_diffs G S L w T A B heven hconn hT.1 hTw
      hA hB hT_A hT_B hAB hcutA hcutB

/-- Lemma 6: A dangerous set intersecting `R` with maximum `d(w, A)` absorbs all of `R`. -/
theorem max_dangerous_absorbs_R {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (A : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L)
    (hcov : ∀ x y : Fin n, IsNeighbor G w x → IsNeighbor G w y → x ≠ y →
      ∃ C : Fin n → Bool, Dangerous G S L w C ∧ C x = true ∧ C y = true)
    (hA : Dangerous G S L w A)
    (hAR : ∃ u : Fin n, InR G S L w u ∧ A u = true)
    (hmax : ∀ X : Fin n → Bool, Dangerous G S L w X →
      (∃ u : Fin n, InR G S L w u ∧ X u = true) →
      G.crossEdges (singleton w) X ≤ G.crossEdges (singleton w) A) :
    ∀ y : Fin n, InR G S L w y → A y = true := by
  intro y hyR
  cases hAy : A y
  · exfalso
    have ⟨x, hxR, hAx⟩ := hAR
    have hxy : x ≠ y := fun h => by rw [h, hAy] at hAx; cases hAx
    have ⟨C, hC, hCx, hCy⟩ := hcov x y hxR.1 hyR.1 hxy
    cases terminal_cut_uncrossing S A C hA.1.2 hC.1.2 with
    | inl hIU =>
      have ⟨hIcut, hUcut⟩ := hIU
      have hIge : L + 1 ≤ G.cutSize (setInter A C) := by
        have hge := hconn _ hIcut
        cases Classical.em (G.cutSize (setInter A C) = L) with
        | inl heq =>
          exact absurd ⟨setInter A C,
            ⟨⟨by simp [setInter, hA.1.1], hIcut⟩, heq⟩,
            by simp [setInter, hAx, hCx]⟩ hxR.2
        | inr hne => omega
      have hsub := cut_submodularity G A C
      have hAd := hA.2
      have hCd := hC.2
      have hUdang : Dangerous G S L w (setUnion A C) :=
        ⟨⟨by simp [setUnion, hA.1.1, hC.1.1], hUcut⟩, by omega⟩
      have hUR : ∃ u : Fin n, InR G S L w u ∧ setUnion A C u = true :=
        ⟨x, hxR, by simp [setUnion, hAx]⟩
      have hle := hmax (setUnion A C) hUdang hUR
      have hlt : G.crossEdges (singleton w) A < G.crossEdges (singleton w) (setUnion A C) :=
        crossEdges_singleton_lt_of_nb G hA.1.1 hUdang.1.1
          (fun z _ hz => by simp [setUnion, hz])
          ⟨y, hyR.1, hAy, by simp [setUnion, hCy]⟩
      omega
    | inr hDiff =>
      have ⟨hACcut, hCAcut⟩ := hDiff
      have hACge : L ≤ G.cutSize (setDiff A C) := hconn _ hACcut
      have hCAge : L + 1 ≤ G.cutSize (setDiff C A) := by
        have hge := hconn _ hCAcut
        cases Classical.em (G.cutSize (setDiff C A) = L) with
        | inl heq =>
          exact absurd ⟨setDiff C A,
            ⟨⟨by simp [setDiff, hC.1.1], hCAcut⟩, heq⟩,
            by simp [setDiff, hCy, hAy]⟩ hyR.2
        | inr hne => omega
      have ⟨_, e, hlink⟩ := hxR.1
      have hcross : 1 ≤ G.crossEdges (setInter A C) (setCompl (setUnion A C)) :=
        crossEdges_pos_of_isLink (isLink_symm hlink)
          (by simp [setInter, hAx, hCx])
          (by simp [setCompl, setUnion, hA.1.1, hC.1.1])
      have hpos := cut_posimodularity G A C
      have hAd := hA.2
      have hCd := hC.2
      omega
  · rfl

/-! ### Truth-Table Identities for Lemma 7 (`three_set_d2_collapse`) -/

theorem inter3_cutSize_decomp_bool (a1 b1 a2 b2 a3 b3 : Bool) :
    let i3u := a1 && (a2 && a3); let i3v := b1 && (b2 && b3)
    let p12u := a1 && a2 && !a3; let p12v := b1 && b2 && !b3
    let p13u := a1 && !a2 && a3; let p13v := b1 && !b2 && b3
    let p23u := !a1 && a2 && a3; let p23v := !b1 && b2 && b3
    let q1u := a1 && !a2 && !a3; let q1v := b1 && !b2 && !b3
    let q2u := !a1 && a2 && !a3; let q2v := !b1 && b2 && !b3
    let q3u := !a1 && !a2 && a3; let q3v := !b1 && !b2 && b3
    let ou := !a1 && !a2 && !a3; let ov := !b1 && !b2 && !b3
    b2n ((i3u && p12v) || (p12u && i3v)) +
    b2n ((i3u && p13v) || (p13u && i3v)) +
    b2n ((i3u && p23v) || (p23u && i3v)) +
    b2n ((i3u && q1v)  || (q1u && i3v)) +
    b2n ((i3u && q2v)  || (q2u && i3v)) +
    b2n ((i3u && q3v)  || (q3u && i3v)) +
    b2n ((i3u && ov)   || (ou && i3v)) =
    b2n (i3u != i3v) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl

theorem inter3_diff1_decomp_bool (a1 b1 a2 b2 a3 b3 : Bool) :
    let i3u := a1 && (a2 && a3); let i3v := b1 && (b2 && b3)
    let p12u := a1 && a2 && !a3; let p12v := b1 && b2 && !b3
    let p13u := a1 && !a2 && a3; let p13v := b1 && !b2 && b3
    let q1u := a1 && !a2 && !a3; let q1v := b1 && !b2 && !b3
    let d1u := a1 && !(a2 && a3); let d1v := b1 && !(b2 && b3)
    b2n ((i3u && p12v) || (p12u && i3v)) +
    b2n ((i3u && p13v) || (p13u && i3v)) +
    b2n ((i3u && q1v)  || (q1u && i3v)) =
    b2n ((i3u && d1v)  || (d1u && i3v)) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl

theorem inter3_diff2_decomp_bool (a1 b1 a2 b2 a3 b3 : Bool) :
    let i3u := a1 && (a2 && a3); let i3v := b1 && (b2 && b3)
    let p12u := a1 && a2 && !a3; let p12v := b1 && b2 && !b3
    let p23u := !a1 && a2 && a3; let p23v := !b1 && b2 && b3
    let q2u := !a1 && a2 && !a3; let q2v := !b1 && b2 && !b3
    let d2u := a2 && !(a1 && a3); let d2v := b2 && !(b1 && b3)
    b2n ((i3u && p12v) || (p12u && i3v)) +
    b2n ((i3u && p23v) || (p23u && i3v)) +
    b2n ((i3u && q2v)  || (q2u && i3v)) =
    b2n ((i3u && d2v)  || (d2u && i3v)) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl

theorem inter3_diff3_decomp_bool (a1 b1 a2 b2 a3 b3 : Bool) :
    let i3u := a1 && (a2 && a3); let i3v := b1 && (b2 && b3)
    let p13u := a1 && !a2 && a3; let p13v := b1 && !b2 && b3
    let p23u := !a1 && a2 && a3; let p23v := !b1 && b2 && b3
    let q3u := !a1 && !a2 && a3; let q3v := !b1 && !b2 && b3
    let d3u := a3 && !(a1 && a2); let d3v := b3 && !(b1 && b2)
    b2n ((i3u && p13v) || (p13u && i3v)) +
    b2n ((i3u && p23v) || (p23u && i3v)) +
    b2n ((i3u && q3v)  || (q3u && i3v)) =
    b2n ((i3u && d3v)  || (d3u && i3v)) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl

theorem inter3_pair12_le_bool (a1 b1 a2 b2 a3 b3 : Bool) :
    let i3u := a1 && (a2 && a3); let i3v := b1 && (b2 && b3)
    let q3u := !a1 && !a2 && a3; let q3v := !b1 && !b2 && b3
    let ou := !a1 && !a2 && !a3; let ov := !b1 && !b2 && !b3
    let i12u := a1 && a2; let i12v := b1 && b2
    let c12u := !(a1 || a2); let c12v := !(b1 || b2)
    b2n ((i3u && ov) || (ou && i3v)) + b2n ((i3u && q3v) || (q3u && i3v)) ≤
    b2n ((i12u && c12v) || (c12u && i12v)) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> decide

theorem inter3_pair13_le_bool (a1 b1 a2 b2 a3 b3 : Bool) :
    let i3u := a1 && (a2 && a3); let i3v := b1 && (b2 && b3)
    let q2u := !a1 && a2 && !a3; let q2v := !b1 && b2 && !b3
    let ou := !a1 && !a2 && !a3; let ov := !b1 && !b2 && !b3
    let i13u := a1 && a3; let i13v := b1 && b3
    let c13u := !(a1 || a3); let c13v := !(b1 || b3)
    b2n ((i3u && ov) || (ou && i3v)) + b2n ((i3u && q2v) || (q2u && i3v)) ≤
    b2n ((i13u && c13v) || (c13u && i13v)) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> decide

theorem inter3_pair23_le_bool (a1 b1 a2 b2 a3 b3 : Bool) :
    let i3u := a1 && (a2 && a3); let i3v := b1 && (b2 && b3)
    let q1u := a1 && !a2 && !a3; let q1v := b1 && !b2 && !b3
    let ou := !a1 && !a2 && !a3; let ov := !b1 && !b2 && !b3
    let i23u := a2 && a3; let i23v := b2 && b3
    let c23u := !(a2 || a3); let c23v := !(b2 || b3)
    b2n ((i3u && ov) || (ou && i3v)) + b2n ((i3u && q1v) || (q1u && i3v)) ≤
    b2n ((i23u && c23v) || (c23u && i23v)) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> decide

/-- Lemma 7: Three-set `(D2)` collapse lemma yielding a bridge `d(X1 ∩ X2 ∩ X3) = 1`. -/
theorem three_set_d2_collapse {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (X1 X2 X3 : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L)
    (h1w : X1 w = false) (h2w : X2 w = false) (h3w : X3 w = false)
    (hd1 : G.cutSize X1 = L + 1) (hd2 : G.cutSize X2 = L + 1) (hd3 : G.cutSize X3 = L + 1)
    (ht12 : Tight G S L w (setDiff X1 X2)) (ht21 : Tight G S L w (setDiff X2 X1))
    (ht13 : Tight G S L w (setDiff X1 X3)) (ht31 : Tight G S L w (setDiff X3 X1))
    (ht23 : Tight G S L w (setDiff X2 X3)) (ht32 : Tight G S L w (setDiff X3 X2))
    (hc12 : G.crossEdges (setInter X1 X2) (setCompl (setUnion X1 X2)) = 1)
    (hc13 : G.crossEdges (setInter X1 X3) (setCompl (setUnion X1 X3)) = 1)
    (hc23 : G.crossEdges (setInter X2 X3) (setCompl (setUnion X2 X3)) = 1)
    (hu : ∃ u : Fin n, IsNeighbor G w u ∧ X1 u = true ∧ X2 u = true ∧ X3 u = true)
    (hy1 : ∃ y : Fin n, IsNeighbor G w y ∧ X1 y = true ∧ X2 y = false ∧ X3 y = false)
    (hy2 : ∃ y : Fin n, IsNeighbor G w y ∧ X1 y = false ∧ X2 y = true ∧ X3 y = false)
    (hy3 : ∃ y : Fin n, IsNeighbor G w y ∧ X1 y = false ∧ X2 y = false ∧ X3 y = true) :
    G.cutSize (setInter X1 (setInter X2 X3)) = 1 := by
  let I3  : Fin n → Bool := setInter X1 (setInter X2 X3)
  let P12 : Fin n → Bool := fun x => X1 x && X2 x && !X3 x
  let P13 : Fin n → Bool := fun x => X1 x && !X2 x && X3 x
  let P23 : Fin n → Bool := fun x => !X1 x && X2 x && X3 x
  let Q1  : Fin n → Bool := fun x => X1 x && !X2 x && !X3 x
  let Q2  : Fin n → Bool := fun x => !X1 x && X2 x && !X3 x
  let Q3  : Fin n → Bool := fun x => !X1 x && !X2 x && X3 x
  let O   : Fin n → Bool := fun x => !X1 x && !X2 x && !X3 x
  -- Step 1: `d(X_i \ (X_j ∩ X_k)) = L` for each `i = 1, 2, 3`.
  have ⟨y1, hy1_nb, hy1_1, hy1_2, hy1_3⟩ := hy1
  have hU1 : Tight G S L w (setUnion (setDiff X1 X2) (setDiff X1 X3)) :=
    ((tight_dangerous_uncross G S L w (setDiff X1 X2) (setDiff X1 X3) hconn
      ht12 ⟨ht13.1, by have := ht13.2; omega⟩
      ⟨y1, hy1_nb, by simp [setDiff, hy1_1, hy1_2], by simp [setDiff, hy1_1, hy1_3]⟩).2.2 ht13.2).1
  have hD1_eq : G.cutSize (setDiff X1 (setInter X2 X3)) = L := by
    rw [← hU1.2]
    apply cutSize_congr
    intro x
    unfold setDiff setInter setUnion
    dsimp only
    cases X1 x <;> cases X2 x <;> cases X3 x <;> rfl
  have ⟨y2, hy2_nb, hy2_1, hy2_2, hy2_3⟩ := hy2
  have hU2 : Tight G S L w (setUnion (setDiff X2 X1) (setDiff X2 X3)) :=
    ((tight_dangerous_uncross G S L w (setDiff X2 X1) (setDiff X2 X3) hconn
      ht21 ⟨ht23.1, by have := ht23.2; omega⟩
      ⟨y2, hy2_nb, by simp [setDiff, hy2_1, hy2_2], by simp [setDiff, hy2_2, hy2_3]⟩).2.2 ht23.2).1
  have hD2_eq : G.cutSize (setDiff X2 (setInter X1 X3)) = L := by
    rw [← hU2.2]
    apply cutSize_congr
    intro x
    unfold setDiff setInter setUnion
    dsimp only
    cases X1 x <;> cases X2 x <;> cases X3 x <;> rfl
  have ⟨y3, hy3_nb, hy3_1, hy3_2, hy3_3⟩ := hy3
  have hU3 : Tight G S L w (setUnion (setDiff X3 X1) (setDiff X3 X2)) :=
    ((tight_dangerous_uncross G S L w (setDiff X3 X1) (setDiff X3 X2) hconn
      ht31 ⟨ht32.1, by have := ht32.2; omega⟩
      ⟨y3, hy3_nb, by simp [setDiff, hy3_1, hy3_3], by simp [setDiff, hy3_2, hy3_3]⟩).2.2 ht32.2).1
  have hD3_eq : G.cutSize (setDiff X3 (setInter X1 X2)) = L := by
    rw [← hU3.2]
    apply cutSize_congr
    intro x
    unfold setDiff setInter setUnion
    dsimp only
    cases X1 x <;> cases X2 x <;> cases X3 x <;> rfl
  -- Step 2: `d(I3, O) = 1` and `d(I3, Q1) = d(I3, Q2) = d(I3, Q3) = 0`.
  have ⟨u, ⟨_, e0, hlink0⟩, hu1, hu2, hu3⟩ := hu
  have hO_ge : 1 ≤ G.crossEdges I3 O :=
    crossEdges_pos_of_isLink (isLink_symm hlink0)
      (by simp [I3, setInter, hu1, hu2, hu3])
      (by simp [O, h1w, h2w, h3w])
  have hOQ3_le : G.crossEdges I3 O + G.crossEdges I3 Q3 ≤
      G.crossEdges (setInter X1 X2) (setCompl (setUnion X1 X2)) := by
    unfold Multigraph.crossEdges
    apply countP_add2_le
    intro e
    exact inter3_pair12_le_bool (X1 (G.u e)) (X1 (G.v e))
      (X2 (G.u e)) (X2 (G.v e)) (X3 (G.u e)) (X3 (G.v e))
  have hOQ2_le : G.crossEdges I3 O + G.crossEdges I3 Q2 ≤
      G.crossEdges (setInter X1 X3) (setCompl (setUnion X1 X3)) := by
    unfold Multigraph.crossEdges
    apply countP_add2_le
    intro e
    exact inter3_pair13_le_bool (X1 (G.u e)) (X1 (G.v e))
      (X2 (G.u e)) (X2 (G.v e)) (X3 (G.u e)) (X3 (G.v e))
  have hOQ1_le : G.crossEdges I3 O + G.crossEdges I3 Q1 ≤
      G.crossEdges (setInter X2 X3) (setCompl (setUnion X2 X3)) := by
    unfold Multigraph.crossEdges
    apply countP_add2_le
    intro e
    exact inter3_pair23_le_bool (X1 (G.u e)) (X1 (G.v e))
      (X2 (G.u e)) (X2 (G.v e)) (X3 (G.u e)) (X3 (G.v e))
  -- Step 3: Venn decompositions of `d(I3)` and `d(I3, X_i \ (X_j ∩ X_k))`.
  have hI3_decomp :
      G.crossEdges I3 P12 + G.crossEdges I3 P13 + G.crossEdges I3 P23 +
        G.crossEdges I3 Q1 + G.crossEdges I3 Q2 + G.crossEdges I3 Q3 +
        G.crossEdges I3 O = G.cutSize I3 := by
    unfold Multigraph.crossEdges Multigraph.cutSize
    apply countP_add7_eq
    intro e
    exact inter3_cutSize_decomp_bool (X1 (G.u e)) (X1 (G.v e))
      (X2 (G.u e)) (X2 (G.v e)) (X3 (G.u e)) (X3 (G.v e))
  have hd1_decomp :
      G.crossEdges I3 P12 + G.crossEdges I3 P13 + G.crossEdges I3 Q1 =
        G.crossEdges I3 (setDiff X1 (setInter X2 X3)) := by
    unfold Multigraph.crossEdges
    apply countP_add3_eq
    intro e
    exact inter3_diff1_decomp_bool (X1 (G.u e)) (X1 (G.v e))
      (X2 (G.u e)) (X2 (G.v e)) (X3 (G.u e)) (X3 (G.v e))
  have hd2_decomp :
      G.crossEdges I3 P12 + G.crossEdges I3 P23 + G.crossEdges I3 Q2 =
        G.crossEdges I3 (setDiff X2 (setInter X1 X3)) := by
    unfold Multigraph.crossEdges
    apply countP_add3_eq
    intro e
    exact inter3_diff2_decomp_bool (X1 (G.u e)) (X1 (G.v e))
      (X2 (G.u e)) (X2 (G.v e)) (X3 (G.u e)) (X3 (G.v e))
  have hd3_decomp :
      G.crossEdges I3 P13 + G.crossEdges I3 P23 + G.crossEdges I3 Q3 =
        G.crossEdges I3 (setDiff X3 (setInter X1 X2)) := by
    unfold Multigraph.crossEdges
    apply countP_add3_eq
    intro e
    exact inter3_diff3_decomp_bool (X1 (G.u e)) (X1 (G.v e))
      (X2 (G.u e)) (X2 (G.v e)) (X3 (G.u e)) (X3 (G.v e))
  -- Step 4: Three `cut_partition_add` equations.
  have hI3_eq2 : ∀ x : Fin n, setInter X2 (setInter X1 X3) x = I3 x := by
    intro x; unfold I3 setInter; cases X1 x <;> cases X2 x <;> cases X3 x <;> rfl
  have hI3_eq3 : ∀ x : Fin n, setInter X3 (setInter X1 X2) x = I3 x := by
    intro x; unfold I3 setInter; cases X1 x <;> cases X2 x <;> cases X3 x <;> rfl
  have hp1 := cut_partition_add G X1 (setInter X2 X3)
  change G.cutSize I3 + G.cutSize (setDiff X1 (setInter X2 X3)) =
    G.cutSize X1 + 2 * G.crossEdges I3 (setDiff X1 (setInter X2 X3)) at hp1
  have hp2 := cut_partition_add G X2 (setInter X1 X3)
  rw [cutSize_congr G hI3_eq2, crossEdges_congr G hI3_eq2 (fun _ => rfl)] at hp2
  have hp3 := cut_partition_add G X3 (setInter X1 X2)
  rw [cutSize_congr G hI3_eq3, crossEdges_congr G hI3_eq3 (fun _ => rfl)] at hp3
  change G.cutSize I3 = 1
  omega

/-- Lemma 8: 3-block arithmetic kill (`4 * d(w) ≤ 3 * d(w) + 3` contradicts `4 ≤ d(w)`). -/
theorem three_block_cover_absurd {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (P1 P2 P3 : Fin n → Bool)
    (hwS : S w = false)
    (hconn : TermEdgeConnAtLeast G S L)
    (hdeg : 4 ≤ G.cutSize (singleton w))
    (h1w : P1 w = false) (h2w : P2 w = false) (h3w : P3 w = false)
    (h12 : ∀ x : Fin n, IsNeighbor G w x → ¬ (P1 x = true ∧ P2 x = true))
    (h13 : ∀ x : Fin n, IsNeighbor G w x → ¬ (P1 x = true ∧ P3 x = true))
    (h23 : ∀ x : Fin n, IsNeighbor G w x → ¬ (P2 x = true ∧ P3 x = true))
    (hcov : ∀ x : Fin n, IsNeighbor G w x → P1 x = true ∨ P2 x = true ∨ P3 x = true)
    (hD12 : ∃ D : Fin n → Bool, Dangerous G S L w D ∧
      (∀ x : Fin n, IsNeighbor G w x → P1 x = true → D x = true) ∧
      (∀ x : Fin n, IsNeighbor G w x → P2 x = true → D x = true))
    (hD13 : ∃ D : Fin n → Bool, Dangerous G S L w D ∧
      (∀ x : Fin n, IsNeighbor G w x → P1 x = true → D x = true) ∧
      (∀ x : Fin n, IsNeighbor G w x → P3 x = true → D x = true))
    (hD23 : ∃ D : Fin n → Bool, Dangerous G S L w D ∧
      (∀ x : Fin n, IsNeighbor G w x → P2 x = true → D x = true) ∧
      (∀ x : Fin n, IsNeighbor G w x → P3 x = true → D x = true)) :
    False := by
  have hsum := cutSize_singleton_eq_sum_three_blocks G w P1 P2 P3 h1w h2w h3w h12 h13 h23 hcov
  have hpair : ∀ (A B : Fin n → Bool),
      A w = false → B w = false →
      (∀ x : Fin n, IsNeighbor G w x → ¬ (A x = true ∧ B x = true)) →
      (∃ D : Fin n → Bool, Dangerous G S L w D ∧
        (∀ x : Fin n, IsNeighbor G w x → A x = true → D x = true) ∧
        (∀ x : Fin n, IsNeighbor G w x → B x = true → D x = true)) →
      2 * (G.crossEdges (singleton w) A + G.crossEdges (singleton w) B) ≤
        G.cutSize (singleton w) + 1 := by
    intro A B hAw hBw hdisj ⟨D, hD, hAD, hBD⟩
    have hadd := crossEdges_singleton_add_disj_nb G hAw hBw hdisj
    have hle : G.crossEdges (singleton w) (setUnion A B) ≤ G.crossEdges (singleton w) D :=
      crossEdges_singleton_le_of_nb G (by simp [setUnion, hAw, hBw]) hD.1.1 (fun x hx hu => by
        cases Bool.or_eq_true_iff.mp hu with
        | inl hA => exact hAD x hx hA
        | inr hB => exact hBD x hx hB)
    have hbd := dangerous_deg_bound G S L w D hwS hconn hD
    omega
  have hb12 := hpair P1 P2 h1w h2w h12 hD12
  have hb13 := hpair P1 P3 h1w h3w h13 hD13
  have hb23 := hpair P2 P3 h2w h3w h23 hD23
  omega

/-! ## 4. Main Proof Branches and Splitting-Off Theorems -/

/-- Helper: given pair coverage on `N_w` and two tight sets containing distinct neighbors `v1 ≠ v2`,
there exists a dangerous set containing both tight sets. -/
theorem exists_dangerous_cover_two_tight {n m : Nat} {G : Multigraph n m}
    {S : Fin n → Bool} {L : Nat} {w : Fin n}
    (hconn : TermEdgeConnAtLeast G S L)
    (hcov : ∀ x y : Fin n, IsNeighbor G w x → IsNeighbor G w y → x ≠ y →
      ∃ C : Fin n → Bool, Dangerous G S L w C ∧ C x = true ∧ C y = true)
    {T1 T2 : Fin n → Bool} (hT1 : Tight G S L w T1) (hT2 : Tight G S L w T2)
    {v1 v2 : Fin n} (hv1 : IsNeighbor G w v1) (hT1v1 : T1 v1 = true)
    (hv2 : IsNeighbor G w v2) (hT2v2 : T2 v2 = true) (hne : v1 ≠ v2) :
    ∃ D : Fin n → Bool, Dangerous G S L w D ∧ setSubset T1 D ∧ setSubset T2 D := by
  have ⟨C', hC', hC'1, hC'2⟩ := hcov v1 v2 hv1 hv2 hne
  have hC1 : Dangerous G S L w (setUnion T1 C') :=
    (tight_dangerous_uncross G S L w T1 C' hconn hT1 hC' ⟨v1, hv1, hT1v1, hC'1⟩).1
  have hC2 : Dangerous G S L w (setUnion T2 (setUnion T1 C')) :=
    (tight_dangerous_uncross G S L w T2 (setUnion T1 C') hconn hT2 hC1
      ⟨v2, hv2, hT2v2, by simp [setUnion, hC'2]⟩).1
  refine ⟨setUnion T2 (setUnion T1 C'), hC2, ?_, ?_⟩
  · intro z hz; simp [setUnion, hz]
  · intro z hz; simp [setUnion, hz]

/-- Helper: given pair coverage on `N_w`, a neighbor `u0`, and a tight set `T` containing
another neighbor `v ≠ u0`, there exists a dangerous set containing `u0` and all of `T`. -/
theorem exists_dangerous_cover_pt_tight {n m : Nat} {G : Multigraph n m}
    {S : Fin n → Bool} {L : Nat} {w : Fin n}
    (hconn : TermEdgeConnAtLeast G S L)
    (hcov : ∀ x y : Fin n, IsNeighbor G w x → IsNeighbor G w y → x ≠ y →
      ∃ C : Fin n → Bool, Dangerous G S L w C ∧ C x = true ∧ C y = true)
    {u0 v : Fin n} {T : Fin n → Bool}
    (hu0 : IsNeighbor G w u0) (hT : Tight G S L w T)
    (hv : IsNeighbor G w v) (hTv : T v = true) (hne : u0 ≠ v) :
    ∃ B : Fin n → Bool, Dangerous G S L w B ∧ B u0 = true ∧ setSubset T B := by
  have ⟨B', hB', hB'u, hB'v⟩ := hcov u0 v hu0 hv hne
  have hB : Dangerous G S L w (setUnion T B') :=
    (tight_dangerous_uncross G S L w T B' hconn hT hB' ⟨v, hv, hTv, hB'v⟩).1
  exact ⟨setUnion T B', hB, by simp [setUnion, hB'u], fun z hz => by simp [setUnion, hz]⟩

/-- Branch 1: `R ≠ ∅` yields a contradiction (even without using `L % 2 = 0`). -/
theorem splitting_off_branch_R_nonempty {n m : Nat}
    (G : Multigraph n m) (S : Fin n → Bool) (L : Nat) (w : Fin n)
    (hwS : S w = false)
    (hconn : TermEdgeConnAtLeast G S L)
    (hnobridge : NoBridgeAt G w)
    (hdeg : 4 ≤ G.cutSize (singleton w))
    (hno : ∀ (e1 e2 : Fin m) (x y : Fin n),
      e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ w → y ≠ w →
      ∃ X : Fin n → Bool, Dangerous G S L w X ∧ X x = true ∧ X y = true)
    (hRne : ∃ u0 : Fin n, InR G S L w u0) :
    False := by
  have hcov : ∀ x y : Fin n, IsNeighbor G w x → IsNeighbor G w y → x ≠ y →
      ∃ C : Fin n → Bool, Dangerous G S L w C ∧ C x = true ∧ C y = true :=
    fun _ _ hx hy hne => no_admissible_pair_covers_neighbors hno hx hy hne
  have ⟨u0, hu0R⟩ := hRne
  -- Step 1: Choose `A` maximizing `score G w A` among dangerous sets intersecting `R`.
  have hclass_ne : ∃ X : Fin n → Bool, Dangerous G S L w X ∧ ∃ u : Fin n, InR G S L w u ∧ X u = true := by
    have ⟨⟨x, y, _, hxnb, hynb, _, hxy, _, _⟩, _⟩ := exists_three_neighbors hwS hconn hdeg hno
    cases Classical.em (u0 = x) with
    | inl heq =>
      have hu0y : u0 ≠ y := heq ▸ hxy
      have ⟨C, hC, hCu, _⟩ := hcov u0 y hu0R.1 hynb hu0y
      exact ⟨C, hC, u0, hu0R, hCu⟩
    | inr hne =>
      have ⟨C, hC, hCu, _⟩ := hcov u0 x hu0R.1 hxnb hne
      exact ⟨C, hC, u0, hu0R, hCu⟩
  have ⟨A, ⟨hA, hAR⟩, hAmax⟩ := exists_max_of_bounded
    (fun X : Fin n → Bool => Dangerous G S L w X ∧ ∃ u : Fin n, InR G S L w u ∧ X u = true)
    (score G w) ((n + 1) * m + n) (fun X _ => score_le_bound G w X) hclass_ne
  have hA_max_deg : ∀ X : Fin n → Bool, Dangerous G S L w X →
      (∃ u : Fin n, InR G S L w u ∧ X u = true) →
      G.crossEdges (singleton w) X ≤ G.crossEdges (singleton w) A :=
    fun X hX hXR => crossEdges_le_of_score_le (hAmax X ⟨hX, hXR⟩)
  have hR_sub_A : ∀ y : Fin n, InR G S L w y → A y = true :=
    max_dangerous_absorbs_R G S L w A hconn hcov hA hAR hA_max_deg
  have hAu0 : A u0 = true := hR_sub_A u0 hu0R
  have hA_absorbs_tight : ∀ T : Fin n → Bool, Tight G S L w T →
      (∃ z : Fin n, IsNeighbor G w z ∧ T z = true ∧ A z = true) →
      setSubset T A := by
    intro T hT hsh
    have hU : Dangerous G S L w (setUnion T A) :=
      (tight_dangerous_uncross G S L w T A hconn hT hA hsh).1
    have hUR : ∃ u : Fin n, InR G S L w u ∧ setUnion T A u = true :=
      ⟨u0, hu0R, by simp [setUnion, hAu0]⟩
    have hsubAU : setSubset A (setUnion T A) := fun z hz => by simp [setUnion, hz]
    have hdegAU : G.crossEdges (singleton w) A ≤ G.crossEdges (singleton w) (setUnion T A) :=
      crossEdges_le_of_subsets G (fun _ h => h) hsubAU
    intro z hTz
    cases hAz : A z
    · exfalso
      have hle := hAmax (setUnion T A) ⟨hU, hUR⟩
      have hlt := score_lt_of_strict_subset hdegAU hsubAU ⟨z, by simp [setUnion, hTz], hAz⟩
      omega
    · rfl
  -- Step 2: Reusable `(A, B)` analysis for any maximal tight block `T` outside `A`.
  have hblock_B : ∀ (T : Fin n → Bool) (v : Fin n),
      MaxTight G S L w T → IsNeighbor G w v → T v = true → A v = false →
      ∃ B : Fin n → Bool,
        Dangerous G S L w B ∧
        B u0 = true ∧
        setSubset T B ∧
        G.cutSize A = L + 1 ∧ G.cutSize B = L + 1 ∧
        Tight G S L w (setDiff A B) ∧ Tight G S L w (setDiff B A) ∧
        G.crossEdges (setInter A B) (setCompl (setUnion A B)) = 1 ∧
        G.crossEdges (singleton w) (setInter A B) = 1 ∧
        (∀ x : Fin n, IsNeighbor G w x → (setInter A B x = true ↔ x = u0)) ∧
        (∀ x : Fin n, IsNeighbor G w x → (B x = true ↔ T x = true ∨ x = u0)) := by
    intro T v hT hv_nb hTv hAv
    have hu0v : u0 ≠ v := fun h => by rw [h, hAv] at hAu0; cases hAu0
    have ⟨B, hB, hBu0, hT_B⟩ := exists_dangerous_cover_pt_tight hconn hcov hu0R.1 hT.1 hv_nb hTv hu0v
    have hnotAU : ¬ Dangerous G S L w (setUnion A B) := by
      intro hAU
      have hle := hA_max_deg (setUnion A B) hAU ⟨u0, hu0R, by simp [setUnion, hAu0]⟩
      have hlt : G.crossEdges (singleton w) A < G.crossEdges (singleton w) (setUnion A B) :=
        crossEdges_singleton_lt_of_nb G hA.1.1 hAU.1.1
          (fun z _ hz => by simp [setUnion, hz])
          ⟨v, hv_nb, hAv, by simp [setUnion, hT_B v hTv]⟩
      omega
    have hD2 := dangerous_uncross_dichotomy G S L w A B hconn hA hB hnotAU
      ⟨u0, hu0R.1, hAu0, hBu0⟩
    cases hD2 with
    | inr hU2 =>
      exfalso
      exact hu0R.2 ⟨setInter A B, hU2.2.2.1, by simp [setInter, hAu0, hBu0]⟩
    | inl hD2 =>
      have ⟨hdA, hdB, htAB, htBA, hcAB, hdwI⟩ := hD2
      have hI_iff : ∀ x : Fin n, IsNeighbor G w x → (setInter A B x = true ↔ x = u0) := by
        intro x hx_nb
        constructor
        · intro hIx
          apply Classical.byContradiction
          intro hxu0
          have h1 : 1 ≤ G.crossEdges (singleton w) (singleton x) :=
            crossEdges_singleton_pos_of_neighbor hx_nb (singleton_self x)
          have h2 : 1 ≤ G.crossEdges (singleton w) (singleton u0) :=
            crossEdges_singleton_pos_of_neighbor hu0R.1 (singleton_self u0)
          have hadd := crossEdges_singleton_add_disj_nb G (w := w)
            (A := singleton x) (B := singleton u0)
            (singleton_ne hx_nb.1.symm) (singleton_ne hu0R.1.1.symm)
            (fun z _ ⟨h1, h2⟩ => hxu0 (((singleton_eq_true_iff x z).mp h1).symm.trans
              ((singleton_eq_true_iff u0 z).mp h2)))
          have hle : G.crossEdges (singleton w) (setUnion (singleton x) (singleton u0)) ≤
              G.crossEdges (singleton w) (setInter A B) :=
            crossEdges_le_of_subsets G (fun _ h => h) (fun z hz => by
              cases Bool.or_eq_true_iff.mp hz with
              | inl h1 => rw [(singleton_eq_true_iff x z).mp h1]; exact hIx
              | inr h2 => rw [(singleton_eq_true_iff u0 z).mp h2]; simp [setInter, hAu0, hBu0])
          omega
        · intro hxu0; subst hxu0; simp [setInter, hAu0, hBu0]
      have hBA_sub_T : setSubset (setDiff B A) T :=
        maxTight_absorbs_tight G S L w T (setDiff B A) hconn hT htBA
          ⟨v, hv_nb, hTv, by simp [setDiff, hT_B v hTv, hAv]⟩
      have hB_iff : ∀ x : Fin n, IsNeighbor G w x → (B x = true ↔ T x = true ∨ x = u0) := by
        intro x hx_nb
        constructor
        · intro hBx
          cases hAx : A x
          · left; exact hBA_sub_T x (by simp [setDiff, hBx, hAx])
          · right; exact (hI_iff x hx_nb).mp (by simp [setInter, hAx, hBx])
        · intro h
          cases h with
          | inl hTx => exact hT_B x hTx
          | inr hxu => subst hxu; exact hBu0
      exact ⟨B, hB, hBu0, hT_B, hdA, hdB, htAB, htBA, hcAB, hdwI, hI_iff, hB_iff⟩
  -- Step 3: Find `T1` outside `A` and apply `hblock_B` to get `B1`.
  have ⟨v1, hv1_nb, hAv1⟩ := dangerous_exists_outside_neighbor G S L w A hwS hconn hdeg hA
  have hv1_notR : ¬ InR G S L w v1 := fun hR => by
    have := hR_sub_A v1 hR; rw [hAv1] at this; cases this
  have hv1_tight : ∃ T : Fin n → Bool, Tight G S L w T ∧ T v1 = true := by
    apply Classical.byContradiction
    intro hnoT
    exact hv1_notR ⟨hv1_nb, hnoT⟩
  have ⟨T1, hT1, hT1v1⟩ := exists_maxTight_of_tight G S L w v1 hv1_tight
  have ⟨B1, hB1, hB1u0, hT1_B1, hdA, hdB1, htAB1, htB1A, hcAB1, _, hI1_iff, hB1_iff⟩ :=
    hblock_B T1 v1 hT1 hv1_nb hT1v1 hAv1
  -- Step 4: Pin down `R = {u0}` and extract `T0 ⊆ A`.
  have hR_eq_u0 : ∀ u : Fin n, InR G S L w u → u = u0 := by
    intro u huR
    have hAu : A u = true := hR_sub_A u huR
    have hBu : B1 u = true := by
      cases h : B1 u
      · exfalso
        exact huR.2 ⟨setDiff A B1, htAB1, by simp [setDiff, hAu, h]⟩
      · rfl
    exact (hI1_iff u huR.1).mp (by simp [setInter, hAu, hBu])
  have hAB1_pos : 1 ≤ G.crossEdges (singleton w) (setDiff A B1) := by
    have hle := hA_max_deg B1 hB1 ⟨u0, hu0R, hB1u0⟩
    have haddA := crossEdges_singleton_add_diff G A B1 hA.1.1
    have haddB := crossEdges_singleton_add_diff G B1 A hB1.1.1
    have hcomm : G.crossEdges (singleton w) (setInter B1 A) =
        G.crossEdges (singleton w) (setInter A B1) :=
      crossEdges_congr G (fun _ => rfl) (fun z => Bool.and_comm (B1 z) (A z))
    have hB1A_pos : 1 ≤ G.crossEdges (singleton w) (setDiff B1 A) :=
      crossEdges_singleton_pos_of_neighbor hv1_nb (by simp [setDiff, hT1_B1 v1 hT1v1, hAv1])
    omega
  have ⟨v0, hv0_nb, hAB1_v0⟩ := exists_neighbor_of_crossEdges_pos G htAB1.1.1 hAB1_pos
  have ⟨hAv0, hnotB1v0⟩ := Bool.and_eq_true_iff.mp hAB1_v0
  have hB1v0 : B1 v0 = false := by cases h : B1 v0 <;> simp_all
  have ⟨T0, hT0, hT0v0⟩ := exists_maxTight_of_tight G S L w v0 ⟨setDiff A B1, htAB1, hAB1_v0⟩
  have hAB1_sub_T0 : setSubset (setDiff A B1) T0 :=
    maxTight_absorbs_tight G S L w T0 (setDiff A B1) hconn hT0 htAB1 ⟨v0, hv0_nb, hT0v0, hAB1_v0⟩
  have hT0_sub_A : setSubset T0 A :=
    hA_absorbs_tight T0 hT0.1 ⟨v0, hv0_nb, hT0v0, hAv0⟩
  have hA_iff : ∀ x : Fin n, IsNeighbor G w x → (A x = true ↔ T0 x = true ∨ x = u0) := by
    intro x hx_nb
    constructor
    · intro hAx
      cases hBx : B1 x
      · left; exact hAB1_sub_T0 x (by simp [setDiff, hAx, hBx])
      · right; exact (hI1_iff x hx_nb).mp (by simp [setInter, hAx, hBx])
    · intro h
      cases h with
      | inl hT0x => exact hT0_sub_A x hT0x
      | inr hxu => subst hxu; exact hAu0
  have hT0u0 : T0 u0 = false := by
    cases h : T0 u0
    · rfl
    · exact absurd ⟨T0, hT0.1, h⟩ hu0R.2
  have hT1u0 : T1 u0 = false := by
    cases h : T1 u0
    · rfl
    · exact absurd ⟨T1, hT1.1, h⟩ hu0R.2
  have hT1_disj_A : ∀ x : Fin n, IsNeighbor G w x → ¬ (T1 x = true ∧ A x = true) := by
    intro x hx_nb ⟨hT1x, hAx⟩
    have hsub := hA_absorbs_tight T1 hT1.1 ⟨x, hx_nb, hT1x, hAx⟩
    have := hsub v1 hT1v1
    rw [hAv1] at this; cases this
  have hT0_disj_T1 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T0 x = true ∧ T1 x = true) :=
    fun x hx ⟨h0, h1⟩ => hT1_disj_A x hx ⟨h1, hT0_sub_A x h0⟩
  -- Step 5: Split on whether `T0, T1, {u0}` cover `N_w`.
  cases Classical.em (∃ v2 : Fin n, IsNeighbor G w v2 ∧
      T0 v2 = false ∧ T1 v2 = false ∧ v2 ≠ u0) with
  | inr hcover =>
    -- Subcase 1a: 3-block arithmetic kill on `T0, T1, singleton u0`.
    have hv01 : v0 ≠ v1 := fun h => by rw [h, hAv1] at hAv0; cases hAv0
    have ⟨C01, hC01, hT0_C01, hT1_C01⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT0.1 hT1.1 hv0_nb hT0v0 hv1_nb hT1v1 hv01
    exact three_block_cover_absurd G S L w T0 T1 (singleton u0) hwS hconn hdeg
      hT0.1.1.1 hT1.1.1.1 (singleton_ne hu0R.1.1.symm)
      hT0_disj_T1
      (fun x _ ⟨h0, hu⟩ => by rw [(singleton_eq_true_iff u0 x).mp hu, hT0u0] at h0; cases h0)
      (fun x _ ⟨h1, hu⟩ => by rw [(singleton_eq_true_iff u0 x).mp hu, hT1u0] at h1; cases h1)
      (fun x hx_nb => by
        cases h0 : T0 x
        · cases h1 : T1 x
          · cases Classical.em (x = u0) with
            | inl h => right; right; subst h; exact singleton_self x
            | inr h => exact absurd ⟨x, hx_nb, h0, h1, h⟩ hcover
          · right; left; rfl
        · left; rfl)
      ⟨C01, hC01, fun x _ h => hT0_C01 x h, fun x _ h => hT1_C01 x h⟩
      ⟨A, hA, fun x _ h => hT0_sub_A x h, fun x _ h => by rw [(singleton_eq_true_iff u0 x).mp h]; exact hAu0⟩
      ⟨B1, hB1, fun x _ h => hT1_B1 x h, fun x _ h => by rw [(singleton_eq_true_iff u0 x).mp h]; exact hB1u0⟩
  | inl hv2_ex =>
    -- Subcase 1b: Fourth neighbor `v2` outside `T0 ∪ T1 ∪ {u0}` → three-set `(D2)` collapse.
    have ⟨v2, hv2_nb, hT0v2, hT1v2, hv2u0⟩ := hv2_ex
    have hAv2 : A v2 = false := by
      cases h : A v2
      · rfl
      · cases (hA_iff v2 hv2_nb).mp h with
        | inl h0 => rw [hT0v2] at h0; cases h0
        | inr hu => exact absurd hu hv2u0
    have hB1v2 : B1 v2 = false := by
      cases h : B1 v2
      · rfl
      · cases (hB1_iff v2 hv2_nb).mp h with
        | inl h1 => rw [hT1v2] at h1; cases h1
        | inr hu => exact absurd hu hv2u0
    have hv2_tight : ∃ T : Fin n → Bool, Tight G S L w T ∧ T v2 = true := by
      apply Classical.byContradiction
      intro hnoT
      exact hv2u0 (hR_eq_u0 v2 ⟨hv2_nb, hnoT⟩)
    have ⟨T2, hT2, hT2v2⟩ := exists_maxTight_of_tight G S L w v2 hv2_tight
    have ⟨B2, hB2, hB2u0, hT2_B2, _, hdB2, htAB2, htB2A, hcAB2, _, _, hB2_iff⟩ :=
      hblock_B T2 v2 hT2 hv2_nb hT2v2 hAv2
    have hT2_disj_A : ∀ x : Fin n, IsNeighbor G w x → ¬ (T2 x = true ∧ A x = true) := by
      intro x hx_nb ⟨hT2x, hAx⟩
      have hsub := hA_absorbs_tight T2 hT2.1 ⟨x, hx_nb, hT2x, hAx⟩
      have := hsub v2 hT2v2
      rw [hAv2] at this; cases this
    have hT2_disj_T1 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T2 x = true ∧ T1 x = true) := by
      intro x hx_nb ⟨hT2x, hT1x⟩
      have hsub := maxTight_absorbs_tight G S L w T1 T2 hconn hT1 hT2.1 ⟨x, hx_nb, hT1x, hT2x⟩
      have := hsub v2 hT2v2
      rw [hT1v2] at this; cases this
    have hB2v0 : B2 v0 = false := by
      cases h : B2 v0
      · rfl
      · cases (hB2_iff v0 hv0_nb).mp h with
        | inl h2 => exact absurd ⟨h2, hAv0⟩ (hT2_disj_A v0 hv0_nb)
        | inr hu => rw [hu, hT0u0] at hT0v0; cases hT0v0
    have hB2v1 : B2 v1 = false := by
      cases h : B2 v1
      · rfl
      · cases (hB2_iff v1 hv1_nb).mp h with
        | inl h2 => exact absurd ⟨h2, hT1v1⟩ (hT2_disj_T1 v1 hv1_nb)
        | inr hu => rw [hu, hT1u0] at hT1v1; cases hT1v1
    -- Show `¬ Dangerous (B1 ∪ B2)`.
    have hnotB12 : ¬ Dangerous G S L w (setUnion B1 B2) := by
      intro hU
      have hUu0 : setUnion B1 B2 u0 = true := by simp [setUnion, hB1u0]
      have hUv1 : setUnion B1 B2 v1 = true := by simp [setUnion, hT1_B1 v1 hT1v1]
      have hUv2 : setUnion B1 B2 v2 = true := by simp [setUnion, hT2_B2 v2 hT2v2]
      have hnotAU : ¬ Dangerous G S L w (setUnion A (setUnion B1 B2)) := by
        intro hAU
        have hle := hA_max_deg _ hAU ⟨u0, hu0R, by simp [setUnion, hAu0]⟩
        have hlt := crossEdges_singleton_lt_of_nb G hA.1.1 hAU.1.1
          (fun z _ hz => by simp [setUnion, hz])
          ⟨v1, hv1_nb, hAv1, by simp [setUnion, hT1_B1 v1 hT1v1]⟩
        omega
      cases dangerous_uncross_dichotomy G S L w A (setUnion B1 B2) hconn hA hU hnotAU
          ⟨u0, hu0R.1, hAu0, hUu0⟩ with
      | inr hU2 =>
        exact hu0R.2 ⟨setInter A (setUnion B1 B2), hU2.2.2.1, by simp [setInter, hAu0, hUu0]⟩
      | inl hD2 =>
        have htUA : Tight G S L w (setDiff (setUnion B1 B2) A) := hD2.2.2.2.1
        have hsub := maxTight_absorbs_tight G S L w T1 (setDiff (setUnion B1 B2) A) hconn hT1 htUA
          ⟨v1, hv1_nb, hT1v1, by simp [setDiff, hUv1, hAv1]⟩
        have hT1v2' := hsub v2 (by simp [setDiff, hUv2, hAv2])
        rw [hT1v2] at hT1v2'; cases hT1v2'
    -- Uncross `(B1, B2)` → `(D2)`.
    cases dangerous_uncross_dichotomy G S L w B1 B2 hconn hB1 hB2 hnotB12
        ⟨u0, hu0R.1, hB1u0, hB2u0⟩ with
    | inr hU2 =>
      exact hu0R.2 ⟨setInter B1 B2, hU2.2.2.1, by simp [setInter, hB1u0, hB2u0]⟩
    | inl hD2_12 =>
      have ⟨_, _, ht12, ht21, hc12, _⟩ := hD2_12
      have hbridge := three_set_d2_collapse G S L w A B1 B2 hconn
        hA.1.1 hB1.1.1 hB2.1.1 hdA hdB1 hdB2
        htAB1 htB1A htAB2 htB2A ht12 ht21
        hcAB1 hcAB2 hc12
        ⟨u0, hu0R.1, hAu0, hB1u0, hB2u0⟩
        ⟨v0, hv0_nb, hAv0, hB1v0, hB2v0⟩
        ⟨v1, hv1_nb, hAv1, hT1_B1 v1 hT1v1, hB2v1⟩
        ⟨v2, hv2_nb, hAv2, hB1v2, hT2_B2 v2 hT2v2⟩
      exact hnobridge (setInter A (setInter B1 B2))
        ⟨u0, by simp [setInter, hAu0, hB1u0, hB2u0]⟩
        (by simp [setInter, hA.1.1])
        hbridge

/-- Branch 2: `R = ∅` yields a contradiction using even `L` (Lemma 5 / Corollary 5.1). -/
theorem splitting_off_branch_R_empty {n m : Nat}
    (G : Multigraph n m) (S : Fin n → Bool) (L : Nat) (w : Fin n)
    (heven : L % 2 = 0)
    (hwS : S w = false)
    (hconn : TermEdgeConnAtLeast G S L)
    (hnobridge : NoBridgeAt G w)
    (hdeg : 4 ≤ G.cutSize (singleton w))
    (hno : ∀ (e1 e2 : Fin m) (x y : Fin n),
      e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ w → y ≠ w →
      ∃ X : Fin n → Bool, Dangerous G S L w X ∧ X x = true ∧ X y = true)
    (hRempty : ∀ x : Fin n, ¬ InR G S L w x) :
    False := by
  have hcov : ∀ x y : Fin n, IsNeighbor G w x → IsNeighbor G w y → x ≠ y →
      ∃ C : Fin n → Bool, Dangerous G S L w C ∧ C x = true ∧ C y = true :=
    fun _ _ hx hy hne => no_admissible_pair_covers_neighbors hno hx hy hne
  have h_all_maxTight : ∀ x : Fin n, IsNeighbor G w x →
      ∃ T : Fin n → Bool, MaxTight G S L w T ∧ T x = true := by
    intro x hx_nb
    have hex : ∃ T : Fin n → Bool, Tight G S L w T ∧ T x = true := by
      apply Classical.byContradiction
      intro hnoT
      exact hRempty x ⟨hx_nb, hnoT⟩
    exact exists_maxTight_of_tight G S L w x hex
  -- Step 1: Choose `A` maximizing `score G w A` among all dangerous sets.
  have ⟨_, ⟨X0, hX0, hX0_deg⟩⟩ := exists_three_neighbors hwS hconn hdeg hno
  have ⟨A, hA, hAmax⟩ := exists_max_of_bounded
    (Dangerous G S L w) (score G w) ((n + 1) * m + n)
    (fun X _ => score_le_bound G w X) ⟨X0, hX0⟩
  have hA_max_deg : ∀ X : Fin n → Bool, Dangerous G S L w X →
      G.crossEdges (singleton w) X ≤ G.crossEdges (singleton w) A :=
    fun X hX => crossEdges_le_of_score_le (hAmax X hX)
  have hA_deg2 : 2 ≤ G.crossEdges (singleton w) A := by
    have := hA_max_deg X0 hX0; omega
  have hA_absorbs_tight : ∀ T : Fin n → Bool, Tight G S L w T →
      (∃ z : Fin n, IsNeighbor G w z ∧ T z = true ∧ A z = true) →
      setSubset T A := by
    intro T hT hsh
    have hU : Dangerous G S L w (setUnion T A) :=
      (tight_dangerous_uncross G S L w T A hconn hT hA hsh).1
    have hsubAU : setSubset A (setUnion T A) := fun z hz => by simp [setUnion, hz]
    have hdegAU : G.crossEdges (singleton w) A ≤ G.crossEdges (singleton w) (setUnion T A) :=
      crossEdges_le_of_subsets G (fun _ h => h) hsubAU
    intro z hTz
    cases hAz : A z
    · exfalso
      have hle := hAmax (setUnion T A) hU
      have hlt := score_lt_of_strict_subset hdegAU hsubAU ⟨z, by simp [setUnion, hTz], hAz⟩
      omega
    · rfl
  -- Step 2: Extract three pairwise disjoint-on-`N_w` maximal tight sets `T1, T2 ⊆ A` and `T3` outside `A`.
  have ⟨v3, hv3_nb, hAv3⟩ := dangerous_exists_outside_neighbor G S L w A hwS hconn hdeg hA
  have ⟨T3, hT3, hT3v3⟩ := h_all_maxTight v3 hv3_nb
  have hT3_disj_A : ∀ x : Fin n, IsNeighbor G w x → ¬ (T3 x = true ∧ A x = true) := by
    intro x hx_nb ⟨hT3x, hAx⟩
    have hsub := hA_absorbs_tight T3 hT3.1 ⟨x, hx_nb, hT3x, hAx⟩
    have := hsub v3 hT3v3
    rw [hAv3] at this; cases this
  have ⟨v1, hv1_nb, hAv1⟩ := exists_neighbor_of_crossEdges_pos G hA.1.1 (by omega : 1 ≤ G.crossEdges (singleton w) A)
  have ⟨T1, hT1, hT1v1⟩ := h_all_maxTight v1 hv1_nb
  have hT1_A : setSubset T1 A := hA_absorbs_tight T1 hT1.1 ⟨v1, hv1_nb, hT1v1, hAv1⟩
  have hT1_disj_T3 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T1 x = true ∧ T3 x = true) :=
    fun x hx ⟨h1, h3⟩ => hT3_disj_A x hx ⟨h3, hT1_A x h1⟩
  have ⟨v2, hv2_nb, hAv2, hT1v2⟩ : ∃ v2 : Fin n, IsNeighbor G w v2 ∧ A v2 = true ∧ T1 v2 = false := by
    apply Classical.byContradiction
    intro hno2
    have hA_eq_T1 : G.crossEdges (singleton w) A = G.crossEdges (singleton w) T1 := by
      apply crossEdges_singleton_eq_of_nb G hA.1.1 hT1.1.1.1
      intro x hx_nb
      constructor
      · intro hAx
        cases h1 : T1 x
        · exact absurd ⟨x, hx_nb, hAx, h1⟩ hno2
        · rfl
      · exact hT1_A x
    have hv13 : v1 ≠ v3 := fun h => by rw [h, hAv3] at hAv1; cases hAv1
    have ⟨D, hD, hT1_D, hT3_D⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT1.1 hT3.1 hv1_nb hT1v1 hv3_nb hT3v3 hv13
    have hadd := crossEdges_singleton_add_disj_nb G hT1.1.1.1 hT3.1.1.1 hT1_disj_T3
    have hle1 : G.crossEdges (singleton w) (setUnion T1 T3) ≤ G.crossEdges (singleton w) D :=
      crossEdges_le_of_subsets G (fun _ h => h) (fun z hz => by
        cases Bool.or_eq_true_iff.mp hz with
        | inl h => exact hT1_D z h
        | inr h => exact hT3_D z h)
    have hle2 := hA_max_deg D hD
    have hT3_pos : 1 ≤ G.crossEdges (singleton w) T3 :=
      crossEdges_singleton_pos_of_neighbor hv3_nb hT3v3
    omega
  have ⟨T2, hT2, hT2v2⟩ := h_all_maxTight v2 hv2_nb
  have hT2_A : setSubset T2 A := hA_absorbs_tight T2 hT2.1 ⟨v2, hv2_nb, hT2v2, hAv2⟩
  have hT1_disj_T2 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T1 x = true ∧ T2 x = true) := by
    intro x hx_nb ⟨h1, h2⟩
    have hsub := maxTight_absorbs_tight G S L w T1 T2 hconn hT1 hT2.1 ⟨x, hx_nb, h1, h2⟩
    have := hsub v2 hT2v2
    rw [hT1v2] at this; cases this
  have hT2_disj_T3 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T2 x = true ∧ T3 x = true) :=
    fun x hx ⟨h2, h3⟩ => hT3_disj_A x hx ⟨h3, hT2_A x h2⟩
  have hv12 : v1 ≠ v2 := fun h => by rw [h, hT1v2] at hT1v1; cases hT1v1
  have hv13 : v1 ≠ v3 := fun h => by rw [h, hAv3] at hAv1; cases hAv1
  have hv23 : v2 ≠ v3 := fun h => by rw [h, hAv3] at hAv2; cases hAv2
  -- Step 3: Split on whether `T1, T2, T3` cover `N_w`.
  cases Classical.em (∃ v4 : Fin n, IsNeighbor G w v4 ∧
      T1 v4 = false ∧ T2 v4 = false ∧ T3 v4 = false) with
  | inr hcover =>
    -- Subcase 2a: 3-block arithmetic kill on `T1, T2, T3`.
    have ⟨D12, hD12, h12_1, h12_2⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT1.1 hT2.1 hv1_nb hT1v1 hv2_nb hT2v2 hv12
    have ⟨D13, hD13, h13_1, h13_3⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT1.1 hT3.1 hv1_nb hT1v1 hv3_nb hT3v3 hv13
    have ⟨D23, hD23, h23_2, h23_3⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT2.1 hT3.1 hv2_nb hT2v2 hv3_nb hT3v3 hv23
    exact three_block_cover_absurd G S L w T1 T2 T3 hwS hconn hdeg
      hT1.1.1.1 hT2.1.1.1 hT3.1.1.1
      hT1_disj_T2 hT1_disj_T3 hT2_disj_T3
      (fun x hx_nb => by
        cases h1 : T1 x
        · cases h2 : T2 x
          · cases h3 : T3 x
            · exact absurd ⟨x, hx_nb, h1, h2, h3⟩ hcover
            · right; right; rfl
          · right; left; rfl
        · left; rfl)
      ⟨D12, hD12, fun x _ h => h12_1 x h, fun x _ h => h12_2 x h⟩
      ⟨D13, hD13, fun x _ h => h13_1 x h, fun x _ h => h13_3 x h⟩
      ⟨D23, hD23, fun x _ h => h23_2 x h, fun x _ h => h23_3 x h⟩
  | inl hv4_ex =>
    -- Subcase 2b: Fourth block `T4` → even-`L` kills `(U2)`, forcing `d(w, A) = 2` and 3-set `(D2)` collapse.
    have ⟨v4, hv4_nb, hT1v4, hT2v4, hT3v4⟩ := hv4_ex
    have ⟨T4, hT4, hT4v4⟩ := h_all_maxTight v4 hv4_nb
    have hT1_disj_T4 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T1 x = true ∧ T4 x = true) := by
      intro x hx_nb ⟨h1, h4⟩
      have hsub := maxTight_absorbs_tight G S L w T1 T4 hconn hT1 hT4.1 ⟨x, hx_nb, h1, h4⟩
      have := hsub v4 hT4v4
      rw [hT1v4] at this; cases this
    have hT2_disj_T4 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T2 x = true ∧ T4 x = true) := by
      intro x hx_nb ⟨h2, h4⟩
      have hsub := maxTight_absorbs_tight G S L w T2 T4 hconn hT2 hT4.1 ⟨x, hx_nb, h2, h4⟩
      have := hsub v4 hT4v4
      rw [hT2v4] at this; cases this
    have hT3_disj_T4 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T3 x = true ∧ T4 x = true) := by
      intro x hx_nb ⟨h3, h4⟩
      have hsub := maxTight_absorbs_tight G S L w T3 T4 hconn hT3 hT4.1 ⟨x, hx_nb, h3, h4⟩
      have := hsub v4 hT4v4
      rw [hT3v4] at this; cases this
    have hT1v3 : T1 v3 = false := by
      cases h : T1 v3
      · rfl
      · exact absurd ⟨h, hT3v3⟩ (hT1_disj_T3 v3 hv3_nb)
    have hT2v1 : T2 v1 = false := by
      cases h : T2 v1
      · rfl
      · exact absurd ⟨hT1v1, h⟩ (hT1_disj_T2 v1 hv1_nb)
    have hT2v3 : T2 v3 = false := by
      cases h : T2 v3
      · rfl
      · exact absurd ⟨h, hT3v3⟩ (hT2_disj_T3 v3 hv3_nb)
    have hT3v1 : T3 v1 = false := by
      cases h : T3 v1
      · rfl
      · exact absurd ⟨hT1v1, h⟩ (hT1_disj_T3 v1 hv1_nb)
    have hT3v2 : T3 v2 = false := by
      cases h : T3 v2
      · rfl
      · exact absurd ⟨hT2v2, h⟩ (hT2_disj_T3 v2 hv2_nb)
    have hT4v1 : T4 v1 = false := by
      cases h : T4 v1
      · rfl
      · exact absurd ⟨hT1v1, h⟩ (hT1_disj_T4 v1 hv1_nb)
    have hT4v2 : T4 v2 = false := by
      cases h : T4 v2
      · rfl
      · exact absurd ⟨hT2v2, h⟩ (hT2_disj_T4 v2 hv2_nb)
    have hT4v3 : T4 v3 = false := by
      cases h : T4 v3
      · rfl
      · exact absurd ⟨hT3v3, h⟩ (hT3_disj_T4 v3 hv3_nb)
    have hv14 : v1 ≠ v4 := fun h => by rw [h, hT1v4] at hT1v1; cases hT1v1
    have ⟨B1, hB1, hT1_B1, hT3_B1⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT1.1 hT3.1 hv1_nb hT1v1 hv3_nb hT3v3 hv13
    have ⟨B2, hB2, hT2_B2, hT3_B2⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT2.1 hT3.1 hv2_nb hT2v2 hv3_nb hT3v3 hv23
    -- Compare `(A, B1)` using Corollary 5.1.
    have hnotAB1 : ¬ Dangerous G S L w (setUnion A B1) := by
      intro hU
      have hle := hA_max_deg _ hU
      have hlt := crossEdges_singleton_lt_of_nb G hA.1.1 hU.1.1
        (fun z _ hz => by simp [setUnion, hz])
        ⟨v3, hv3_nb, hAv3, by simp [setUnion, hT3_B1 v3 hT3v3]⟩
      omega
    have hD2_AB1 := even_forces_d2_of_tight_blocks G S L w T1 T2 T3 A B1 heven hconn
      hT1 hT2 hT3 ⟨v1, hv1_nb, hT1v1⟩ ⟨v2, hT1v2, hT2v2⟩ ⟨v3, hT1v3, hT3v3⟩
      hA hB1 hT1_A hT2_A hT1_B1 hT3_B1 hnotAB1
    have ⟨hdA, hdB1, htAB1, htB1A, hcAB1, hdw_I1⟩ := hD2_AB1
    have hT1_deg1 : G.crossEdges (singleton w) T1 = 1 := by
      have hpos := crossEdges_singleton_pos_of_neighbor hv1_nb hT1v1
      have hle : G.crossEdges (singleton w) T1 ≤ G.crossEdges (singleton w) (setInter A B1) :=
        crossEdges_le_of_subsets G (fun _ h => h) (fun z hz => by simp [setInter, hT1_A z hz, hT1_B1 z hz])
      omega
    have hI1_iff : ∀ x : Fin n, IsNeighbor G w x → (setInter A B1 x = true ↔ T1 x = true) := by
      intro x hx_nb
      constructor
      · intro hIx
        cases h1 : T1 x
        · exfalso
          have hlt := crossEdges_singleton_lt_of_nb G hT1.1.1.1 (by simp [setInter, hA.1.1])
            (fun z _ hz => by simp [setInter, hT1_A z hz, hT1_B1 z hz])
            ⟨x, hx_nb, h1, hIx⟩
          omega
        · rfl
      · intro h1; simp [setInter, hT1_A x h1, hT1_B1 x h1]
    have hB1v2 : B1 v2 = false := by
      cases h : B1 v2
      · rfl
      · have h1 := (hI1_iff v2 hv2_nb).mp (by simp [setInter, hAv2, h])
        rw [hT1v2] at h1; cases h1
    have hAB1_sub_T2 : setSubset (setDiff A B1) T2 :=
      maxTight_absorbs_tight G S L w T2 (setDiff A B1) hconn hT2 htAB1
        ⟨v2, hv2_nb, hT2v2, by simp [setDiff, hAv2, hB1v2]⟩
    have hA_iff : ∀ x : Fin n, IsNeighbor G w x → (A x = true ↔ T1 x = true ∨ T2 x = true) := by
      intro x hx_nb
      constructor
      · intro hAx
        cases hBx : B1 x
        · right; exact hAB1_sub_T2 x (by simp [setDiff, hAx, hBx])
        · left; exact (hI1_iff x hx_nb).mp (by simp [setInter, hAx, hBx])
      · intro h
        cases h with
        | inl h1 => exact hT1_A x h1
        | inr h2 => exact hT2_A x h2
    -- Compare `(A, B2)` using Corollary 5.1 to get `d(w, T2) = 1`.
    have hnotAB2 : ¬ Dangerous G S L w (setUnion A B2) := by
      intro hU
      have hle := hA_max_deg _ hU
      have hlt := crossEdges_singleton_lt_of_nb G hA.1.1 hU.1.1
        (fun z _ hz => by simp [setUnion, hz])
        ⟨v3, hv3_nb, hAv3, by simp [setUnion, hT3_B2 v3 hT3v3]⟩
      omega
    have hD2_AB2 := even_forces_d2_of_tight_blocks G S L w T2 T1 T3 A B2 heven hconn
      hT2 hT1 hT3 ⟨v2, hv2_nb, hT2v2⟩ ⟨v1, hT2v1, hT1v1⟩ ⟨v3, hT2v3, hT3v3⟩
      hA hB2 hT2_A hT1_A hT2_B2 hT3_B2 hnotAB2
    have hdw_I2 := hD2_AB2.2.2.2.2.2
    have hT2_deg1 : G.crossEdges (singleton w) T2 = 1 := by
      have hpos := crossEdges_singleton_pos_of_neighbor hv2_nb hT2v2
      have hle : G.crossEdges (singleton w) T2 ≤ G.crossEdges (singleton w) (setInter A B2) :=
        crossEdges_le_of_subsets G (fun _ h => h) (fun z hz => by simp [setInter, hT2_A z hz, hT2_B2 z hz])
      omega
    -- Hence `d(w, A) = 2`, so EVERY dangerous set has `d(w, X) ≤ 2`!
    have hA_deg_eq2 : G.crossEdges (singleton w) A = 2 := by
      have heq := crossEdges_singleton_eq_of_nb G (Y := setUnion T1 T2)
        hA.1.1 (by simp [setUnion, hT1.1.1.1, hT2.1.1.1])
        (fun x hx_nb => by
          rw [hA_iff x hx_nb]
          unfold setUnion
          exact Bool.or_eq_true_iff.symm)
      have hadd := crossEdges_singleton_add_disj_nb G hT1.1.1.1 hT2.1.1.1 hT1_disj_T2
      omega
    have hall_le2 : ∀ X : Fin n → Bool, Dangerous G S L w X →
        G.crossEdges (singleton w) X ≤ 2 := by
      intro X hX; have := hA_max_deg X hX; omega
    -- Form `X3` covering `T1 ∪ T4`, and apply Corollary 5.1 + Lemma 7 to `(A, B1, X3)`.
    have ⟨X3, hX3, hT1_X3, hT4_X3⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT1.1 hT4.1 hv1_nb hT1v1 hv4_nb hT4v4 hv14
    have hAv4 : A v4 = false := by
      cases h : A v4
      · rfl
      · cases (hA_iff v4 hv4_nb).mp h with
        | inl h1 => rw [hT1v4] at h1; cases h1
        | inr h2 => rw [hT2v4] at h2; cases h2
    -- Pin down `B1` and `X3` on `N_w` using `d(w, ·) ≤ 2`.
    have hB1_iff : ∀ x : Fin n, IsNeighbor G w x → (B1 x = true ↔ T1 x = true ∨ T3 x = true) := by
      have hU13_eq2 : G.crossEdges (singleton w) (setUnion T1 T3) = 2 := by
        have hadd := crossEdges_singleton_add_disj_nb G hT1.1.1.1 hT3.1.1.1 hT1_disj_T3
        have hpos := crossEdges_singleton_pos_of_neighbor hv3_nb hT3v3
        have hle1 : G.crossEdges (singleton w) (setUnion T1 T3) ≤ G.crossEdges (singleton w) B1 :=
          crossEdges_le_of_subsets G (fun _ h => h) (fun z hz => by
            cases Bool.or_eq_true_iff.mp hz with
            | inl h => exact hT1_B1 z h
            | inr h => exact hT3_B1 z h)
        have hle2 := hall_le2 B1 hB1
        omega
      intro x hx_nb
      constructor
      · intro hB1x
        cases h1 : T1 x
        · cases h3 : T3 x
          · exfalso
            have hlt := crossEdges_singleton_lt_of_nb G (X := setUnion T1 T3)
              (by simp [setUnion, hT1.1.1.1, hT3.1.1.1]) hB1.1.1
              (fun z _ hz => by
                cases Bool.or_eq_true_iff.mp hz with
                | inl h => exact hT1_B1 z h
                | inr h => exact hT3_B1 z h)
              ⟨x, hx_nb, by simp [setUnion, h1, h3], hB1x⟩
            have hle2 := hall_le2 B1 hB1
            omega
          · right; rfl
        · left; rfl
      · intro h
        cases h with
        | inl h1 => exact hT1_B1 x h1
        | inr h3 => exact hT3_B1 x h3
    have hX3_iff : ∀ x : Fin n, IsNeighbor G w x → (X3 x = true ↔ T1 x = true ∨ T4 x = true) := by
      have hU14_eq2 : G.crossEdges (singleton w) (setUnion T1 T4) = 2 := by
        have hadd := crossEdges_singleton_add_disj_nb G hT1.1.1.1 hT4.1.1.1 hT1_disj_T4
        have hpos := crossEdges_singleton_pos_of_neighbor hv4_nb hT4v4
        have hle1 : G.crossEdges (singleton w) (setUnion T1 T4) ≤ G.crossEdges (singleton w) X3 :=
          crossEdges_le_of_subsets G (fun _ h => h) (fun z hz => by
            cases Bool.or_eq_true_iff.mp hz with
            | inl h => exact hT1_X3 z h
            | inr h => exact hT4_X3 z h)
        have hle2 := hall_le2 X3 hX3
        omega
      intro x hx_nb
      constructor
      · intro hX3x
        cases h1 : T1 x
        · cases h4 : T4 x
          · exfalso
            have hlt := crossEdges_singleton_lt_of_nb G (X := setUnion T1 T4)
              (by simp [setUnion, hT1.1.1.1, hT4.1.1.1]) hX3.1.1
              (fun z _ hz => by
                cases Bool.or_eq_true_iff.mp hz with
                | inl h => exact hT1_X3 z h
                | inr h => exact hT4_X3 z h)
              ⟨x, hx_nb, by simp [setUnion, h1, h4], hX3x⟩
            have hle2 := hall_le2 X3 hX3
            omega
          · right; rfl
        · left; rfl
      · intro h
        cases h with
        | inl h1 => exact hT1_X3 x h1
        | inr h4 => exact hT4_X3 x h4
    have hB1v4 : B1 v4 = false := by
      cases h : B1 v4
      · rfl
      · cases (hB1_iff v4 hv4_nb).mp h with
        | inl h1 => rw [hT1v4] at h1; cases h1
        | inr h3 => rw [hT3v4] at h3; cases h3
    have hX3v2 : X3 v2 = false := by
      cases h : X3 v2
      · rfl
      · cases (hX3_iff v2 hv2_nb).mp h with
        | inl h1 => rw [hT1v2] at h1; cases h1
        | inr h4 => rw [hT4v2] at h4; cases h4
    have hX3v3 : X3 v3 = false := by
      cases h : X3 v3
      · rfl
      · cases (hX3_iff v3 hv3_nb).mp h with
        | inl h1 => rw [hT1v3] at h1; cases h1
        | inr h4 => rw [hT4v3] at h4; cases h4
    -- `(A, X3)` satisfies `(D2)`.
    have hnotAX3 : ¬ Dangerous G S L w (setUnion A X3) := by
      intro hU
      have hle := hall_le2 _ hU
      have hlt := crossEdges_singleton_lt_of_nb G hA.1.1 hU.1.1
        (fun z _ hz => by simp [setUnion, hz])
        ⟨v4, hv4_nb, hAv4, by simp [setUnion, hT4_X3 v4 hT4v4]⟩
      omega
    have hD2_AX3 := even_forces_d2_of_tight_blocks G S L w T1 T2 T4 A X3 heven hconn
      hT1 hT2 hT4 ⟨v1, hv1_nb, hT1v1⟩ ⟨v2, hT1v2, hT2v2⟩ ⟨v4, hT1v4, hT4v4⟩
      hA hX3 hT1_A hT2_A hT1_X3 hT4_X3 hnotAX3
    have ⟨_, hdX3, htAX3, htX3A, hcAX3, _⟩ := hD2_AX3
    -- `(B1, X3)` satisfies `(D2)`.
    have hB1_deg2 : G.crossEdges (singleton w) B1 = 2 := by
      have hadd := crossEdges_singleton_add_disj_nb G hT1.1.1.1 hT3.1.1.1 hT1_disj_T3
      have hpos := crossEdges_singleton_pos_of_neighbor hv3_nb hT3v3
      have hle1 : G.crossEdges (singleton w) (setUnion T1 T3) ≤ G.crossEdges (singleton w) B1 :=
        crossEdges_le_of_subsets G (fun _ h => h) (fun z hz => by
          cases Bool.or_eq_true_iff.mp hz with
          | inl h => exact hT1_B1 z h
          | inr h => exact hT3_B1 z h)
      have hle2 := hall_le2 B1 hB1
      omega
    have hnotB1X3 : ¬ Dangerous G S L w (setUnion B1 X3) := by
      intro hU
      have hle := hall_le2 _ hU
      have hlt := crossEdges_singleton_lt_of_nb G hB1.1.1 hU.1.1
        (fun z _ hz => by simp [setUnion, hz])
        ⟨v4, hv4_nb, hB1v4, by simp [setUnion, hT4_X3 v4 hT4v4]⟩
      omega
    have hD2_B1X3 := even_forces_d2_of_tight_blocks G S L w T1 T3 T4 B1 X3 heven hconn
      hT1 hT3 hT4 ⟨v1, hv1_nb, hT1v1⟩ ⟨v3, hT1v3, hT3v3⟩ ⟨v4, hT1v4, hT4v4⟩
      hB1 hX3 hT1_B1 hT3_B1 hT1_X3 hT4_X3 hnotB1X3
    have ⟨_, _, htB1X3, htX3B1, hcB1X3, _⟩ := hD2_B1X3
    -- Apply Lemma 7 (`three_set_d2_collapse`) to `(A, B1, X3)`.
    have hbridge := three_set_d2_collapse G S L w A B1 X3 hconn
      hA.1.1 hB1.1.1 hX3.1.1 hdA hdB1 hdX3
      htAB1 htB1A htAX3 htX3A htB1X3 htX3B1
      hcAB1 hcAX3 hcB1X3
      ⟨v1, hv1_nb, hAv1, hT1_B1 v1 hT1v1, hT1_X3 v1 hT1v1⟩
      ⟨v2, hv2_nb, hAv2, hB1v2, hX3v2⟩
      ⟨v3, hv3_nb, hAv3, hT3_B1 v3 hT3v3, hX3v3⟩
      ⟨v4, hv4_nb, hAv4, hB1v4, hT4_X3 v4 hT4v4⟩
    exact hnobridge (setInter A (setInter B1 X3))
      ⟨v1, by simp [setInter, hAv1, hT1_B1 v1 hT1v1, hT1_X3 v1 hT1v1]⟩
      (by simp [setInter, hA.1.1])
      hbridge

/-- Pure combinatorial Terminal-Cut Splitting-Off Theorem for any even `L`. -/
theorem terminal_splitting_off_pair_even {n m : Nat}
    (G : Multigraph n m) (S : Fin n → Bool) (L : Nat) (w : Fin n)
    (heven : L % 2 = 0)
    (hnoloop : NoLoopsAt G w)
    (hwS : S w = false)
    (hconn : TermEdgeConnAtLeast G S L)
    (hnobridge : NoBridgeAt G w)
    (hdeg : 4 ≤ G.cutSize (singleton w)) :
    ∃ (e1 e2 : Fin m) (x y : Fin n),
      e1 ≠ e2 ∧
      G.isLink e1 w x ∧
      G.isLink e2 w y ∧
      x ≠ w ∧ y ≠ w ∧
      ¬ ∃ X : Fin n → Bool, Dangerous G S L w X ∧ X x = true ∧ X y = true := by
  have _ := hnoloop
  apply Classical.byContradiction
  intro hno_pair
  have hno : ∀ (e1 e2 : Fin m) (x y : Fin n),
      e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ w → y ≠ w →
      ∃ X : Fin n → Bool, Dangerous G S L w X ∧ X x = true ∧ X y = true := by
    intro e1 e2 x y hne hl1 hl2 hxw hyw
    apply Classical.byContradiction
    intro hnodang
    exact hno_pair ⟨e1, e2, x, y, hne, hl1, hl2, hxw, hyw, hnodang⟩
  cases Classical.em (∃ u0 : Fin n, InR G S L w u0) with
  | inl hRne =>
    exact splitting_off_branch_R_nonempty G S L w hwS hconn hnobridge hdeg hno hRne
  | inr hRempty =>
    exact splitting_off_branch_R_empty G S L w heven hwS hconn hnobridge hdeg hno
      (fun x hx => hRempty ⟨x, hx⟩)

/-- Helper: to prove `TermEdgeConnAtLeast G S L`, it suffices to check valid cuts avoiding `w`. -/
theorem termEdgeConn_of_false_at {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    {L : Nat} (w : Fin n)
    (h : ∀ X : Fin n → Bool, Valid S w X → L ≤ G.cutSize X) :
    TermEdgeConnAtLeast G S L := by
  intro X hX
  cases hXw : X w
  · exact h X ⟨hXw, hX⟩
  · rw [← cutSize_compl G X]
    exact h (setCompl X) ⟨by simp [setCompl, hXw], (isTerminalCut_compl S X).mpr hX⟩

/-- Claim A (`L = 6`) GraphOps-integrated Splitting-Off Theorem:
for any loopless edge-critical 6-terminal-edge-connected multigraph `G` and Steiner vertex `w`
of cut-degree `≥ 4`, there is an admissible pair `(e1, e2)` preserving `TermEdgeConnAtLeast · S 6`
either via `splitOffSame` (parallel edges to the same neighbor) or `splitOffDiff` (distinct neighbors). -/
theorem terminal_splitting_off_six_graphOps {n m : Nat}
    (G : Multigraph n m) (S : Fin n → Bool) (w : Fin n)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hwS : S w = false)
    (hconn : TermEdgeConnAtLeast G S 6)
    (hcrit : EdgeCritical G S 6)
    (hdeg : 4 ≤ cutDeg G w) :
    (∃ (e1 e2 : Fin m) (x : Fin n),
      e1 ≠ e2 ∧ G.isLink e1 w x ∧ G.isLink e2 w x ∧
      TermEdgeConnAtLeast (splitOffSame G e1 e2) S 6)
    ∨
    (∃ (e1 e2 : Fin m) (x y : Fin n),
      e1 ≠ e2 ∧ x ≠ y ∧ G.isLink e1 w x ∧ G.isLink e2 w y ∧
      TermEdgeConnAtLeast (splitOffDiff G e1 e2 x y) S 6) := by
  have hnoloop : NoLoopsAt G w := by
    intro e ⟨hu, hv⟩
    have hl := hloopless e
    unfold Multigraph.isLoop at hl
    rw [hu, hv, beq_self_eq_true] at hl
    cases hl
  have hnobridge : NoBridgeAt G w :=
    noBridgeAt_of_edgeCritical G S 6 w (by omega) hconn hcrit
  have ⟨e1, e2, x, y, hne, hl1, hl2, _, _, hnodang⟩ :=
    terminal_splitting_off_pair_even G S 6 w (by omega) hnoloop hwS hconn hnobridge hdeg
  by_cases hxy : x = y
  · subst hxy
    left
    refine ⟨e1, e2, x, hne, hl1, hl2, ?_⟩
    apply termEdgeConn_of_false_at w
    intro X ⟨hXw, hXcut⟩
    have hcs := splitOffSame_cutSize G hne hl1 hl2 X hXw
    have hge : 6 ≤ G.cutSize X := hconn X hXcut
    cases hXx : X x
    · rw [hXx] at hcs; simp at hcs; omega
    · rw [hXx] at hcs; simp at hcs
      have h8 : 8 ≤ G.cutSize X := by
        apply Classical.byContradiction
        intro hlt
        exact hnodang ⟨X, ⟨⟨hXw, hXcut⟩, by omega⟩, hXx, hXx⟩
      omega
  · right
    refine ⟨e1, e2, x, y, hne, hxy, hl1, hl2, ?_⟩
    apply termEdgeConn_of_false_at w
    intro X ⟨hXw, hXcut⟩
    have hcs := splitOffDiff_cutSize G hne hl1 hl2 X hXw
    have hge : 6 ≤ G.cutSize X := hconn X hXcut
    cases hXx : X x <;> cases hXy : X y
    · rw [hXx, hXy] at hcs; simp at hcs; omega
    · rw [hXx, hXy] at hcs; simp at hcs; omega
    · rw [hXx, hXy] at hcs; simp at hcs; omega
    · rw [hXx, hXy] at hcs; simp at hcs
      have h8 : 8 ≤ G.cutSize X := by
        apply Classical.byContradiction
        intro hlt
        exact hnodang ⟨X, ⟨⟨hXw, hXcut⟩, by omega⟩, hXx, hXy⟩
      omega

end Kriesell
