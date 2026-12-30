/-
  Kriesell/Matroid.lean (prototype: work/WS3_Matroid_Proto.lean)
  Abstract finite matroids on `Fin m`, rank & submodularity, loop-masked minors,
  submodular minimizer lattice, and polymatroid greedy dominance `(EU)` + base extension
  over exact rationals `Kriesell.Q`.

  Pure Lean 4.37.0 core (`Init` + `Kriesell.GraphOps` + `Kriesell.Rat`):
  ZERO Mathlib, ZERO external dependencies, ZERO `sorry`, ZERO custom axioms.
-/

import Kriesell.GraphOps
import Kriesell.Rat

namespace Kriesell

open KriesellPilot

/-! ## 1. Subset Utilities, `allSubsets`, and Finite Sums (`Nat` & `Q`) -/

def setEmpty {m : Nat} : Fin m → Bool := fun _ => false
def setUniv  {m : Nat} : Fin m → Bool := fun _ => true

def setInsert {m : Nat} (e : Fin m) (A : Fin m → Bool) : Fin m → Bool :=
  fun x => (x == e) || A x

def setErase {m : Nat} (e : Fin m) (A : Fin m → Bool) : Fin m → Bool :=
  fun x => !(x == e) && A x

def setSub {m : Nat} (A B : Fin m → Bool) : Prop :=
  ∀ e : Fin m, A e = true → B e = true

theorem setSub_refl {m : Nat} (A : Fin m → Bool) : setSub A A :=
  fun _ h => h

theorem setSub_trans {m : Nat} {A B C : Fin m → Bool}
    (h1 : setSub A B) (h2 : setSub B C) : setSub A C :=
  fun e he => h2 e (h1 e he)

theorem setSub_empty {m : Nat} (A : Fin m → Bool) : setSub setEmpty A :=
  fun _ h => by cases h

theorem setSub_univ {m : Nat} (A : Fin m → Bool) : setSub A setUniv :=
  fun _ _ => rfl

theorem setSub_insert {m : Nat} (e : Fin m) (A : Fin m → Bool) :
    setSub A (setInsert e A) := by
  intro x hx
  unfold setInsert
  rw [hx]
  cases (x == e) <;> rfl

theorem setCard_insert_of_false {m : Nat} {e : Fin m} {A : Fin m → Bool}
    (h : A e = false) : setCard (setInsert e A) = setCard A + 1 := by
  have h1 := countP_remove_one (setInsert e A) (noDup_finRange m) (mem_finRange e)
  have h2 := countP_remove_one A (noDup_finRange m) (mem_finRange e)
  have hcongr :
      (List.finRange m).countP (fun x => (x != e) && setInsert e A x) =
      (List.finRange m).countP (fun x => (x != e) && A x) := by
    apply countP_congr
    intro x _
    unfold setInsert bne
    cases (x == e) <;> cases A x <;> rfl
  have he1 : setInsert e A e = true := by
    unfold setInsert
    rw [beq_self_eq_true]
    rfl
  unfold setCard
  rw [hcongr] at h1
  rw [he1] at h1
  rw [h] at h2
  unfold b2n at h1 h2
  simp at h1 h2
  omega

theorem setCard_erase_add {m : Nat} (e : Fin m) (A : Fin m → Bool) :
    setCard (setErase e A) + b2n (A e) = setCard A := by
  have h := countP_remove_one A (noDup_finRange m) (mem_finRange e)
  have hcongr :
      (List.finRange m).countP (fun x => (x != e) && A x) =
      (List.finRange m).countP (setErase e A) := by
    apply countP_congr
    intro x _
    rfl
  unfold setCard
  rw [← hcongr]
  exact h

theorem setCard_union_inter {m : Nat} (A B : Fin m → Bool) :
    setCard (setInter A B) + setCard (setUnion A B) = setCard A + setCard B := by
  have h : ∀ l : List (Fin m),
      l.countP (setInter A B) + l.countP (setUnion A B) = l.countP A + l.countP B := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [countP_cons_b2n, countP_cons_b2n, countP_cons_b2n, countP_cons_b2n]
      unfold setInter setUnion at ih ⊢
      unfold b2n
      cases A x <;> cases B x <;> simp <;> omega
  exact h (List.finRange m)

theorem setCard_union_of_disj {m : Nat} {A B : Fin m → Bool}
    (hdisj : ∀ e, A e = true → B e = false) :
    setCard (setUnion A B) = setCard A + setCard B := by
  have hinter : setCard (setInter A B) = 0 := by
    rw [setCard_eq_zero_iff]
    intro e
    unfold setInter
    cases hA : A e
    · rfl
    · rw [hdisj e hA]; rfl
  have hmod := setCard_union_inter A B
  omega

def allSubsets : (m : Nat) → List (Fin m → Bool)
  | 0 => [fun x => Fin.elim0 x]
  | m + 1 =>
    let prev := allSubsets m
    prev.map (fun f x => if h : x.val < m then f ⟨x.val, h⟩ else false) ++
    prev.map (fun f x => if h : x.val < m then f ⟨x.val, h⟩ else true)

theorem mem_allSubsets : ∀ (m : Nat) (A : Fin m → Bool), A ∈ allSubsets m
  | 0, A => by
    have heq : A = (fun x : Fin 0 => Fin.elim0 x) := funext (fun x => Fin.elim0 x)
    rw [heq]
    exact List.Mem.head _
  | m + 1, A => by
    let A' : Fin m → Bool := fun x => A ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
    have ih : A' ∈ allSubsets m := mem_allSubsets m A'
    unfold allSubsets
    dsimp only
    rw [List.mem_append]
    cases hlast : A ⟨m, Nat.lt_succ_self m⟩ with
    | false =>
      left
      apply List.mem_map.mpr
      refine ⟨A', ih, funext fun x => ?_⟩
      dsimp only [A']
      split
      · next hlt => rfl
      · next hge =>
        have := x.isLt
        have hxm : x = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
        rw [hxm, hlast]
    | true =>
      right
      apply List.mem_map.mpr
      refine ⟨A', ih, funext fun x => ?_⟩
      dsimp only [A']
      split
      · next hlt => rfl
      · next hge =>
        have := x.isLt
        have hxm : x = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
        rw [hxm, hlast]

def sumFin (n : Nat) (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldr (fun i acc => f i + acc) 0

def sumSet {m : Nat} (A : Fin m → Bool) (f : Fin m → Nat) : Nat :=
  sumFin m (fun e => if A e then f e else 0)

def sumFinQ (m : Nat) (f : Fin m → Q) : Q :=
  (List.finRange m).foldr (fun i acc => f i + acc) 0

def sumSubsetQ {m : Nat} (y : Fin m → Q) (A : Fin m → Bool) : Q :=
  sumFinQ m (fun e => if A e then y e else 0)

/-! ### List-Fold Helpers for `sumFin` and `sumFinQ` -/

private theorem foldr_nat_congr {α : Type u} {f g : α → Nat} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) →
      l.foldr (fun i acc => f i + acc) 0 = l.foldr (fun i acc => g i + acc) 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.foldr_cons]
    rw [h a (List.Mem.head _), foldr_nat_congr l (fun x hx => h x (List.Mem.tail _ hx))]

private theorem foldr_nat_add {α : Type u} (f g : α → Nat) :
    ∀ (l : List α),
      l.foldr (fun i acc => (f i + g i) + acc) 0 =
      l.foldr (fun i acc => f i + acc) 0 + l.foldr (fun i acc => g i + acc) 0
  | [] => rfl
  | a :: l => by
    simp only [List.foldr_cons]
    have ih := foldr_nat_add f g l
    omega

private theorem foldr_nat_le {α : Type u} {f g : α → Nat} :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) →
      l.foldr (fun i acc => f i + acc) 0 ≤ l.foldr (fun i acc => g i + acc) 0
  | [], _ => Nat.le_refl 0
  | a :: l, h => by
    simp only [List.foldr_cons]
    have h1 := h a (List.Mem.head _)
    have h2 := foldr_nat_le l (fun x hx => h x (List.Mem.tail _ hx))
    omega

private theorem foldr_nat_zero {α : Type u} :
    ∀ (l : List α), l.foldr (fun _ acc => 0 + acc) 0 = 0
  | [] => rfl
  | _ :: l => by
    change 0 + l.foldr (fun _ acc => 0 + acc) 0 = 0
    rw [Nat.zero_add]
    exact foldr_nat_zero l

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g :=
  foldr_nat_congr (List.finRange n) (fun i _ => h i)

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g :=
  foldr_nat_add f g (List.finRange n)

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g :=
  foldr_nat_le (List.finRange n) (fun i _ => h i)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 :=
  foldr_nat_zero (List.finRange n)

private theorem foldr_Q_congr {α : Type u} {f g : α → Q} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) →
      l.foldr (fun i acc => f i + acc) 0 = l.foldr (fun i acc => g i + acc) 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.foldr_cons]
    rw [h a (List.Mem.head _), foldr_Q_congr l (fun x hx => h x (List.Mem.tail _ hx))]

private theorem foldr_Q_zero {α : Type u} :
    ∀ (l : List α), l.foldr (fun _ acc => (0 : Q) + acc) 0 = 0
  | [] => rfl
  | _ :: l => by
    simp only [List.foldr_cons]
    rw [Q.zero_add]
    exact foldr_Q_zero l

private theorem foldr_Q_add {α : Type u} (f g : α → Q) :
    ∀ (l : List α),
      l.foldr (fun i acc => (f i + g i) + acc) 0 =
      l.foldr (fun i acc => f i + acc) 0 + l.foldr (fun i acc => g i + acc) 0
  | [] => by simp only [List.foldr_nil]; exact (Q.add_zero 0).symm
  | a :: l => by
    simp only [List.foldr_cons]
    rw [foldr_Q_add f g l]
    let sf := l.foldr (fun i acc => f i + acc) 0
    change (f a + g a) + (sf + l.foldr (fun i acc => g i + acc) 0) =
           (f a + sf) + (g a + l.foldr (fun i acc => g i + acc) 0)
    rw [Q.add_assoc (f a) (g a), Q.add_assoc (f a),
        ← Q.add_assoc (g a), Q.add_comm (g a) sf, Q.add_assoc sf]

private theorem foldr_Q_neg {α : Type u} (f : α → Q) :
    ∀ (l : List α),
      l.foldr (fun i acc => (-f i) + acc) 0 = -(l.foldr (fun i acc => f i + acc) 0)
  | [] => by simp only [List.foldr_nil]; exact Q.neg_zero.symm
  | a :: l => by
    simp only [List.foldr_cons]
    rw [foldr_Q_neg f l]
    let s := l.foldr (fun i acc => f i + acc) 0
    change -f a + -s = -(f a + s)
    have hsum : (-f a + -s) + (f a + s) = 0 := by
      rw [Q.add_assoc (-f a), ← Q.add_assoc (-s), Q.add_comm (-s) (f a),
          Q.add_assoc (f a), Q.neg_add_cancel, Q.add_zero, Q.neg_add_cancel]
    have h1 := congrArg (· + -(f a + s)) hsum
    rw [Q.zero_add, Q.add_assoc (-f a + -s), Q.add_neg_cancel, Q.add_zero] at h1
    exact h1

private theorem foldr_Q_le {α : Type u} {f g : α → Q} :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) →
      l.foldr (fun i acc => f i + acc) 0 ≤ l.foldr (fun i acc => g i + acc) 0
  | [], _ => Q.le_refl 0
  | a :: l, h => by
    simp only [List.foldr_cons]
    exact Q.add_le_add (h a (List.Mem.head _)) (foldr_Q_le l (fun x hx => h x (List.Mem.tail _ hx)))

private theorem foldr_Q_ofNat {α : Type u} (f : α → Nat) :
    ∀ (l : List α),
      l.foldr (fun i acc => Q.ofNat (f i) + acc) 0 =
      Q.ofNat (l.foldr (fun i acc => f i + acc) 0)
  | [] => rfl
  | a :: l => by
    simp only [List.foldr_cons]
    rw [foldr_Q_ofNat f l, ← Q.ofNat_add]

private theorem foldr_Q_const_mul {α : Type u} (c : Q) (f : α → Q) :
    ∀ (l : List α),
      l.foldr (fun i acc => c * f i + acc) 0 =
      c * l.foldr (fun i acc => f i + acc) 0
  | [] => by simp only [List.foldr_nil]; exact (Q.mul_zero c).symm
  | a :: l => by
    simp only [List.foldr_cons]
    rw [foldr_Q_const_mul c f l, ← Q.left_distrib]

private theorem foldr_Q_countP {α : Type u} (p : α → Bool) :
    ∀ (l : List α),
      l.foldr (fun i acc => (if p i then (1 : Q) else 0) + acc) 0 = Q.ofNat (l.countP p)
  | [] => rfl
  | a :: l => by
    simp only [List.foldr_cons]
    rw [foldr_Q_countP p l, countP_cons_b2n, Q.ofNat_add]
    unfold b2n
    cases p a <;> simp [Q.ofNat_zero, Q.ofNat_one]

private theorem foldr_Q_update_add {α : Type u} [DecidableEq α] (f : α → Q) (e0 : α) (δ : Q) :
    ∀ {l : List α}, NoDup l → e0 ∈ l →
      l.foldr (fun i acc => (if i = e0 then f i + δ else f i) + acc) 0 =
      l.foldr (fun i acc => f i + acc) 0 + δ
  | [], _, h => absurd h (by simp)
  | a :: l, .cons hnot hnd, hmem => by
    simp only [List.foldr_cons]
    cases hmem with
    | head =>
      have hcongr :
          l.foldr (fun i acc => (if i = e0 then f i + δ else f i) + acc) 0 =
          l.foldr (fun i acc => f i + acc) 0 := by
        apply foldr_Q_congr l
        intro x hx
        have hxa : x ≠ e0 := fun heq => hnot (heq ▸ hx)
        simp [hxa]
      simp only [↓reduceIte]
      rw [hcongr, Q.add_assoc, Q.add_comm δ, ← Q.add_assoc]
    | tail _ hmem' =>
      have hae : a ≠ e0 := fun heq => hnot (heq ▸ hmem')
      simp only [hae, ↓reduceIte]
      rw [foldr_Q_update_add f e0 δ hnd hmem', Q.add_assoc]

theorem sumFinQ_congr {m : Nat} {f g : Fin m → Q} (h : ∀ i, f i = g i) :
    sumFinQ m f = sumFinQ m g :=
  foldr_Q_congr (List.finRange m) (fun i _ => h i)

theorem sumFinQ_zero (m : Nat) : sumFinQ m (fun _ => 0) = 0 :=
  foldr_Q_zero (List.finRange m)

theorem sumFinQ_add {m : Nat} (f g : Fin m → Q) :
    sumFinQ m (fun i => f i + g i) = sumFinQ m f + sumFinQ m g :=
  foldr_Q_add f g (List.finRange m)

theorem sumFinQ_sub {m : Nat} (f g : Fin m → Q) :
    sumFinQ m (fun i => f i - g i) = sumFinQ m f - sumFinQ m g := by
  have h1 : sumFinQ m (fun i => f i - g i) = sumFinQ m (fun i => f i + (-g i)) :=
    sumFinQ_congr (fun i => Q.sub_eq_add_neg (f i) (g i))
  rw [h1, sumFinQ_add, Q.sub_eq_add_neg]
  exact congrArg (sumFinQ m f + ·) (foldr_Q_neg g (List.finRange m))

theorem sumFinQ_le {m : Nat} {f g : Fin m → Q} (h : ∀ i, f i ≤ g i) :
    sumFinQ m f ≤ sumFinQ m g :=
  foldr_Q_le (List.finRange m) (fun i _ => h i)

theorem sumFinQ_ofNat {m : Nat} (f : Fin m → Nat) :
    sumFinQ m (fun i => Q.ofNat (f i)) = Q.ofNat (sumFin m f) :=
  foldr_Q_ofNat f (List.finRange m)

theorem sumFinQ_const_mul {m : Nat} (c : Q) (f : Fin m → Q) :
    sumFinQ m (fun i => c * f i) = c * sumFinQ m f :=
  foldr_Q_const_mul c f (List.finRange m)

theorem sumSubsetQ_empty {m : Nat} (y : Fin m → Q) :
    sumSubsetQ y setEmpty = 0 := by
  unfold sumSubsetQ setEmpty
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact sumFinQ_zero m

theorem sumSubsetQ_univ {m : Nat} (y : Fin m → Q) :
    sumSubsetQ y setUniv = sumFinQ m y := by
  unfold sumSubsetQ setUniv
  apply sumFinQ_congr
  intro _; rfl

theorem sumSubsetQ_congr {m : Nat} {y1 y2 : Fin m → Q} {A B : Fin m → Bool}
    (h : ∀ e, (if A e then y1 e else 0) = (if B e then y2 e else 0)) :
    sumSubsetQ y1 A = sumSubsetQ y2 B :=
  sumFinQ_congr h

theorem sumSubsetQ_mono {m : Nat} {y1 y2 : Fin m → Q} (h : ∀ e, y1 e ≤ y2 e)
    (A : Fin m → Bool) : sumSubsetQ y1 A ≤ sumSubsetQ y2 A := by
  unfold sumSubsetQ
  apply sumFinQ_le
  intro e
  cases A e
  · exact Q.le_refl 0
  · exact h e

theorem sumSubsetQ_ones {m : Nat} (A : Fin m → Bool) :
    sumSubsetQ (fun _ => (1 : Q)) A = Q.ofNat (setCard A) :=
  foldr_Q_countP A (List.finRange m)

theorem sumSubsetQ_compl {m : Nat} (y : Fin m → Q) (A : Fin m → Bool) :
    sumSubsetQ y A + sumSubsetQ y (setCompl A) = sumFinQ m y := by
  unfold sumSubsetQ setCompl
  rw [← sumFinQ_add]
  apply sumFinQ_congr
  intro e
  cases A e
  · simp [Q.zero_add]
  · simp [Q.add_zero]

theorem sumSubsetQ_modular {m : Nat} (y : Fin m → Q) (A B : Fin m → Bool) :
    sumSubsetQ y (setInter A B) + sumSubsetQ y (setUnion A B) =
    sumSubsetQ y A + sumSubsetQ y B := by
  unfold sumSubsetQ setInter setUnion
  rw [← sumFinQ_add, ← sumFinQ_add]
  apply sumFinQ_congr
  intro e
  cases A e <;> cases B e <;> simp [Q.add_zero, Q.zero_add]

theorem sumSubsetQ_singleton {m : Nat} (y : Fin m → Q) (e0 : Fin m) :
    sumSubsetQ y (fun e => e == e0) = y e0 := by
  unfold sumSubsetQ
  have h := foldr_Q_update_add (fun _ : Fin m => (0 : Q)) e0 (y e0)
    (noDup_finRange m) (mem_finRange e0)
  rw [foldr_Q_zero, Q.zero_add] at h
  rw [← h]
  apply sumFinQ_congr
  intro e
  cases decEq e e0 with
  | isTrue he =>
    subst he
    simp
  | isFalse he =>
    have hbeq : (e == e0) = false := by
      cases hb : (e == e0)
      · rfl
      · exact absurd (beq_iff_eq.mp hb) he
    simp [he, hbeq]

private theorem sumSubsetQ_update_true {m : Nat} (y : Fin m → Q) (e0 : Fin m) (δ : Q)
    {A : Fin m → Bool} (hA : A e0 = true) :
    sumSubsetQ (fun e => if e = e0 then y e + δ else y e) A = sumSubsetQ y A + δ := by
  unfold sumSubsetQ sumFinQ
  have h := foldr_Q_update_add (fun e => if A e then y e else 0) e0 δ
    (noDup_finRange m) (mem_finRange e0)
  rw [← h]
  apply foldr_Q_congr
  intro e _
  cases decEq e e0 with
  | isTrue he => subst he; simp [hA]
  | isFalse he => simp [he]

private theorem sumSubsetQ_update_false {m : Nat} (y : Fin m → Q) (e0 : Fin m) (δ : Q)
    {A : Fin m → Bool} (hA : A e0 = false) :
    sumSubsetQ (fun e => if e = e0 then y e + δ else y e) A = sumSubsetQ y A := by
  unfold sumSubsetQ
  apply sumFinQ_congr
  intro e
  cases decEq e e0 with
  | isTrue he => subst he; simp [hA]
  | isFalse he => simp [he]

/-! ## 2. Elementary Bounded Maximization and Minimization Helpers -/

private theorem exists_max_of_bounded {α : Type u} (P : α → Prop) (f : α → Nat) :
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
      subst hm0
      exact hPm,
     fun j hj => by omega⟩
  | k + 1, ⟨m, hm, hPm⟩ => by
    cases Classical.em (∃ r, r ≤ k ∧ P r) with
    | inl hex => exact exists_min_nat_aux P k hex
    | inr hno =>
      have hmk : m = k + 1 := by
        cases Nat.lt_or_ge m (k + 1) with
        | inl hlt => exact absurd ⟨m, by omega, hPm⟩ hno
        | inr hge => omega
      subst hmk
      exact ⟨k + 1, hPm, fun j hj hPj => hno ⟨j, by omega, hPj⟩⟩

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ k, P k) :
    ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  have ⟨k, hk⟩ := h
  exact exists_min_nat_aux P k ⟨k, Nat.le_refl k, hk⟩

private theorem exists_min_in_list_Q {α : Type u} (P : α → Prop) (f : α → Q) :
    ∀ (l : List α), (∃ a, a ∈ l ∧ P a) →
      ∃ a, a ∈ l ∧ P a ∧ ∀ b, b ∈ l → P b → f a ≤ f b
  | [], ⟨_, h, _⟩ => absurd h (by simp)
  | x :: xs, hex => by
    cases Classical.em (P x) with
    | inl hPx =>
      cases Classical.em (∃ b, b ∈ xs ∧ P b) with
      | inl hex' =>
        have ⟨a, ha_mem, hPa, ha_min⟩ := exists_min_in_list_Q P f xs hex'
        cases Q.le_total (f x) (f a) with
        | inl hle =>
          refine ⟨x, List.Mem.head _, hPx, fun b hb hPb => ?_⟩
          cases hb with
          | head => exact Q.le_refl _
          | tail _ hb' => exact Q.le_trans hle (ha_min b hb' hPb)
        | inr hle =>
          refine ⟨a, List.Mem.tail _ ha_mem, hPa, fun b hb hPb => ?_⟩
          cases hb with
          | head => exact hle
          | tail _ hb' => exact ha_min b hb' hPb
      | inr hno =>
        refine ⟨x, List.Mem.head _, hPx, fun b hb hPb => ?_⟩
        cases hb with
        | head => exact Q.le_refl _
        | tail _ hb' => exact absurd ⟨b, hb', hPb⟩ hno
    | inr hnPx =>
      have hex' : ∃ b, b ∈ xs ∧ P b := by
        have ⟨a, ha, hPa⟩ := hex
        cases ha with
        | head => exact absurd hPa hnPx
        | tail _ ha' => exact ⟨a, ha', hPa⟩
      have ⟨a, ha_mem, hPa, ha_min⟩ := exists_min_in_list_Q P f xs hex'
      refine ⟨a, List.Mem.tail _ ha_mem, hPa, fun b hb hPb => ?_⟩
      cases hb with
      | head => exact absurd hPb hnPx
      | tail _ hb' => exact ha_min b hb' hPb

private theorem exists_min_subset_Q {m : Nat} (P : (Fin m → Bool) → Prop)
    (f : (Fin m → Bool) → Q) (h : ∃ A, P A) :
    ∃ A, P A ∧ ∀ B, P B → f A ≤ f B := by
  have ⟨A0, hA0⟩ := h
  have ⟨A, _, hPA, hmin⟩ := exists_min_in_list_Q P f (allSubsets m)
    ⟨A0, mem_allSubsets m A0, hA0⟩
  exact ⟨A, hPA, fun B hPB => hmin B (mem_allSubsets m B) hPB⟩

/-! ## 3. Abstract Finite Matroids on `Fin m` -/

structure Matroid (m : Nat) where
  Indep : (Fin m → Bool) → Prop
  indep_empty : Indep setEmpty
  indep_subset : ∀ I J : Fin m → Bool, setSub I J → Indep J → Indep I
  indep_exchange : ∀ I J : Fin m → Bool,
    Indep I → Indep J → setCard I < setCard J →
    ∃ e : Fin m, J e = true ∧ I e = false ∧ Indep (setInsert e I)

namespace Matroid

private theorem exists_max_indep_in {m : Nat} (M : Matroid m) (A : Fin m → Bool) :
    ∃ I : Fin m → Bool, (setSub I A ∧ M.Indep I) ∧
      ∀ J : Fin m → Bool, (setSub J A ∧ M.Indep J) → setCard J ≤ setCard I :=
  exists_max_of_bounded (fun I => setSub I A ∧ M.Indep I) setCard m
    ⟨setEmpty, setSub_empty A, M.indep_empty⟩
    (fun I _ => setCard_le_n I)

noncomputable def rank {m : Nat} (M : Matroid m) (A : Fin m → Bool) : Nat :=
  setCard (Classical.choose (exists_max_indep_in M A))

def IsBase {m : Nat} (M : Matroid m) (B : Fin m → Bool) : Prop :=
  M.Indep B ∧ setCard B = M.rank setUniv

theorem exists_indep_subset_eq_rank {m : Nat} (M : Matroid m) (A : Fin m → Bool) :
    ∃ I, setSub I A ∧ M.Indep I ∧ setCard I = M.rank A :=
  let h := Classical.choose_spec (exists_max_indep_in M A)
  ⟨Classical.choose (exists_max_indep_in M A), h.1.1, h.1.2, rfl⟩

theorem card_le_rank {m : Nat} (M : Matroid m) {I A : Fin m → Bool}
    (hsub : setSub I A) (hI : M.Indep I) : setCard I ≤ M.rank A :=
  (Classical.choose_spec (exists_max_indep_in M A)).2 I ⟨hsub, hI⟩

theorem rank_empty {m : Nat} (M : Matroid m) : M.rank setEmpty = 0 := by
  have ⟨I, hsub, _, hcard⟩ := exists_indep_subset_eq_rank M setEmpty
  have hle : setCard I ≤ setCard (setEmpty (m := m)) := setCard_le hsub
  have hempty : setCard (setEmpty (m := m)) = 0 := setCard_empty m
  omega

theorem rank_le_card {m : Nat} (M : Matroid m) (A : Fin m → Bool) :
    M.rank A ≤ setCard A := by
  have ⟨I, hsub, _, hcard⟩ := exists_indep_subset_eq_rank M A
  rw [← hcard]
  exact setCard_le hsub

theorem rank_mono {m : Nat} (M : Matroid m) {A B : Fin m → Bool} (h : setSub A B) :
    M.rank A ≤ M.rank B := by
  have ⟨I, hsub, hI, hcard⟩ := exists_indep_subset_eq_rank M A
  rw [← hcard]
  exact card_le_rank M (setSub_trans hsub h) hI

theorem rank_congr {m : Nat} (M : Matroid m) {A B : Fin m → Bool} (h : ∀ e, A e = B e) :
    M.rank A = M.rank B := by
  have h1 : M.rank A ≤ M.rank B := rank_mono M (fun e he => by rw [← h e]; exact he)
  have h2 : M.rank B ≤ M.rank A := rank_mono M (fun e he => by rw [h e]; exact he)
  omega

theorem rank_insert_le {m : Nat} (M : Matroid m) (e : Fin m) (A : Fin m → Bool) :
    M.rank (setInsert e A) ≤ M.rank A + 1 := by
  have ⟨I, hsub, hI, hcard⟩ := exists_indep_subset_eq_rank M (setInsert e A)
  have hsub' : setSub (setErase e I) A := by
    intro x hx
    unfold setErase at hx
    have ⟨hne, hxI⟩ := Bool.and_eq_true_iff.mp hx
    have hxin := hsub x hxI
    unfold setInsert at hxin
    cases hxe : (x == e)
    · rw [hxe, Bool.false_or] at hxin; exact hxin
    · rw [hxe] at hne; cases hne
  have hI' : M.Indep (setErase e I) :=
    M.indep_subset (setErase e I) I (fun x hx => (Bool.and_eq_true_iff.mp hx).2) hI
  have hle : setCard (setErase e I) ≤ M.rank A := card_le_rank M hsub' hI'
  have herase := setCard_erase_add e I
  have hb2n : b2n (I e) ≤ 1 := by unfold b2n; cases I e <;> simp
  omega

private theorem indep_extend_in_set {m : Nat} (M : Matroid m) (A : Fin m → Bool)
    {I : Fin m → Bool} (hsub : setSub I A) (hI : M.Indep I) :
    ∃ B : Fin m → Bool, setSub I B ∧ setSub B A ∧ M.Indep B ∧ setCard B = M.rank A := by
  have ⟨B, ⟨hIB, hBA, hBind⟩, hmax⟩ :=
    exists_max_of_bounded
      (fun B : Fin m → Bool => setSub I B ∧ setSub B A ∧ M.Indep B)
      setCard m
      ⟨I, setSub_refl I, hsub, hI⟩
      (fun B _ => setCard_le_n B)
  refine ⟨B, hIB, hBA, hBind, ?_⟩
  have hle : setCard B ≤ M.rank A := card_le_rank M hBA hBind
  cases Nat.lt_or_ge (setCard B) (M.rank A) with
  | inr hge => omega
  | inl hlt =>
    exfalso
    have ⟨J, hJA, hJind, hJcard⟩ := exists_indep_subset_eq_rank M A
    rw [← hJcard] at hlt
    have ⟨e, hJe, hBe, hins⟩ := M.indep_exchange B J hBind hJind hlt
    have hB' : setSub I (setInsert e B) ∧ setSub (setInsert e B) A ∧ M.Indep (setInsert e B) := by
      refine ⟨setSub_trans hIB (setSub_insert e B), ?_, hins⟩
      intro x hx
      unfold setInsert at hx
      cases Bool.or_eq_true_iff.mp hx with
      | inl hxe => rw [beq_iff_eq.mp hxe]; exact hJA e hJe
      | inr hxB => exact hBA x hxB
    have hle' := hmax (setInsert e B) hB'
    have hcard_ins := setCard_insert_of_false hBe
    omega

theorem rank_submod {m : Nat} (M : Matroid m) (A B : Fin m → Bool) :
    M.rank (setInter A B) + M.rank (setUnion A B) ≤ M.rank A + M.rank B := by
  have ⟨I0, hI0sub, hI0ind, hI0card⟩ := exists_indep_subset_eq_rank M (setInter A B)
  have hI0_union : setSub I0 (setUnion A B) := fun e he => by
    have h := hI0sub e he
    unfold setInter at h
    unfold setUnion
    rw [(Bool.and_eq_true_iff.mp h).1]
    rfl
  have ⟨I1, h01, h1U, hI1ind, hI1card⟩ := indep_extend_in_set M (setUnion A B) hI0_union hI0ind
  have hA_ind : M.Indep (setInter I1 A) :=
    M.indep_subset (setInter I1 A) I1 (fun e he => (Bool.and_eq_true_iff.mp he).1) hI1ind
  have hB_ind : M.Indep (setInter I1 B) :=
    M.indep_subset (setInter I1 B) I1 (fun e he => (Bool.and_eq_true_iff.mp he).1) hI1ind
  have hA_le : setCard (setInter I1 A) ≤ M.rank A :=
    card_le_rank M (fun e he => (Bool.and_eq_true_iff.mp he).2) hA_ind
  have hB_le : setCard (setInter I1 B) ≤ M.rank B :=
    card_le_rank M (fun e he => (Bool.and_eq_true_iff.mp he).2) hB_ind
  have hI0_le : setCard I0 ≤ setCard (setInter I1 (setInter A B)) := by
    apply setCard_le
    intro e he
    have h1 := h01 e he
    have h2 := hI0sub e he
    unfold setInter at h2 ⊢
    rw [h1, h2]
    rfl
  have hmod := setCard_union_inter (setInter I1 A) (setInter I1 B)
  have hinter_eq : setCard (setInter (setInter I1 A) (setInter I1 B)) =
      setCard (setInter I1 (setInter A B)) := by
    apply setCard_congr
    intro e
    unfold setInter
    cases I1 e <;> cases A e <;> cases B e <;> rfl
  have hunion_eq : setCard (setUnion (setInter I1 A) (setInter I1 B)) = setCard I1 := by
    apply setCard_congr
    intro e
    unfold setUnion setInter
    cases h1 : I1 e
    · rfl
    · have hu := h1U e h1
      unfold setUnion at hu
      cases hA : A e <;> cases hB : B e <;> simp_all
  rw [hinter_eq, hunion_eq] at hmod
  omega

theorem rank_eq_card_iff_indep {m : Nat} (M : Matroid m) (A : Fin m → Bool) :
    M.rank A = setCard A ↔ M.Indep A := by
  constructor
  · intro heq
    have ⟨I, hsub, hI, hcard⟩ := exists_indep_subset_eq_rank M A
    have hA_sub_I : setSub A I := by
      intro e hAe
      cases hIe : I e with
      | true => rfl
      | false =>
        have hlt := setCard_lt hsub ⟨e, hAe, hIe⟩
        omega
    exact M.indep_subset A I hA_sub_I hI
  · intro hA
    have h1 := rank_le_card M A
    have h2 := card_le_rank M (setSub_refl A) hA
    omega

theorem indep_of_all_card_le_rank {m : Nat} (M : Matroid m) (A : Fin m → Bool)
    (h : ∀ B, setSub B A → setCard B ≤ M.rank B) : M.Indep A := by
  apply (rank_eq_card_iff_indep M A).mp
  have h1 := rank_le_card M A
  have h2 := h A (setSub_refl A)
  omega

theorem exists_base {m : Nat} (M : Matroid m) : ∃ B, M.IsBase B := by
  have ⟨B, _, hBind, hcard⟩ := exists_indep_subset_eq_rank M setUniv
  exact ⟨B, hBind, hcard⟩

theorem indep_extend_to_base {m : Nat} (M : Matroid m) {I : Fin m → Bool} (hI : M.Indep I) :
    ∃ B, setSub I B ∧ M.IsBase B := by
  have ⟨B, hIB, _, hBind, hcard⟩ := indep_extend_in_set M setUniv (setSub_univ I) hI
  exact ⟨B, hIB, hBind, hcard⟩

/-! ### Loop-Masked Minors on Same `Fin m` -/

def delete {m : Nat} (M : Matroid m) (E0 : Fin m → Bool) : Matroid m where
  Indep := fun I => (∀ e, E0 e = true → I e = false) ∧ M.Indep I
  indep_empty := ⟨fun _ _ => rfl, M.indep_empty⟩
  indep_subset := fun I J hsub ⟨hdisj, hJ⟩ =>
    ⟨fun e he => (by
      cases hI : I e
      · rfl
      · have hJe := hsub e hI
        rw [hdisj e he] at hJe
        cases hJe),
     M.indep_subset I J hsub hJ⟩
  indep_exchange := fun I J ⟨hIdisj, hI⟩ ⟨hJdisj, hJ⟩ hlt => by
    have ⟨e, hJe, hIe, hins⟩ := M.indep_exchange I J hI hJ hlt
    refine ⟨e, hJe, hIe, ⟨?_, hins⟩⟩
    intro x hx
    unfold setInsert
    have hIx := hIdisj x hx
    have hxe : (x == e) = false := by
      cases hb : (x == e)
      · rfl
      · rw [beq_iff_eq.mp hb] at hx
        rw [hJdisj e hx] at hJe
        cases hJe
    rw [hxe, hIx]; rfl

def contract {m : Nat} (M : Matroid m) (E1 : Fin m → Bool) (hE1 : M.Indep E1) : Matroid m where
  Indep := fun I => (∀ e, E1 e = true → I e = false) ∧ M.Indep (setUnion I E1)
  indep_empty := ⟨fun _ _ => rfl,
    M.indep_subset (setUnion setEmpty E1) E1
      (fun e he => by unfold setUnion setEmpty at he; exact he) hE1⟩
  indep_subset := fun I J hsub ⟨hdisj, hJ⟩ =>
    ⟨fun e he => (by
      cases hI : I e
      · rfl
      · have hJe := hsub e hI
        rw [hdisj e he] at hJe
        cases hJe),
     M.indep_subset (setUnion I E1) (setUnion J E1)
       (fun e he => by
         unfold setUnion at he ⊢
         cases Bool.or_eq_true_iff.mp he with
         | inl hIe => rw [hsub e hIe]; rfl
         | inr hEe => rw [hEe, Bool.or_true]) hJ⟩
  indep_exchange := fun I J ⟨hIdisj, hI⟩ ⟨hJdisj, hJ⟩ hlt => by
    have hcardI : setCard (setUnion I E1) = setCard I + setCard E1 :=
      setCard_union_of_disj (fun e hIe => by
        cases hEe : E1 e
        · rfl
        · rw [hIdisj e hEe] at hIe; cases hIe)
    have hcardJ : setCard (setUnion J E1) = setCard J + setCard E1 :=
      setCard_union_of_disj (fun e hJe => by
        cases hEe : E1 e
        · rfl
        · rw [hJdisj e hEe] at hJe; cases hJe)
    have hlt' : setCard (setUnion I E1) < setCard (setUnion J E1) := by omega
    have ⟨e, hJeU, hIeU, hins⟩ := M.indep_exchange (setUnion I E1) (setUnion J E1) hI hJ hlt'
    unfold setUnion at hJeU hIeU
    have hIe : I e = false := by
      cases h1 : I e
      · rfl
      · rw [h1, Bool.true_or] at hIeU; cases hIeU
    have hEe : E1 e = false := by
      cases h1 : E1 e
      · rfl
      · rw [h1, Bool.or_true] at hIeU; cases hIeU
    have hJe : J e = true := by
      rw [hEe, Bool.or_false] at hJeU; exact hJeU
    refine ⟨e, hJe, hIe, ⟨?_, ?_⟩⟩
    · intro x hx
      unfold setInsert
      have hxe : (x == e) = false := by
        cases hb : (x == e)
        · rfl
        · rw [beq_iff_eq.mp hb] at hx
          rw [hEe] at hx; cases hx
      rw [hxe, hIdisj x hx]; rfl
    · exact M.indep_subset (setUnion (setInsert e I) E1) (setInsert e (setUnion I E1))
        (fun x hx => by
          unfold setUnion setInsert at hx ⊢
          cases hxe : (x == e) <;> cases hIx : I x <;> cases hEx : E1 x <;>
            simp [hxe, hIx, hEx] at hx ⊢) hins

def minor {m : Nat} (M : Matroid m) (E0 E1 : Fin m → Bool)
    (hdisj : ∀ e, E0 e = true → E1 e = false) (hE1 : M.Indep E1) : Matroid m :=
  (M.delete E0).contract E1 ⟨hdisj, hE1⟩

theorem rank_delete {m : Nat} (M : Matroid m) (E0 A : Fin m → Bool) :
    (M.delete E0).rank A = M.rank (setDiff A E0) := by
  have hle1 : (M.delete E0).rank A ≤ M.rank (setDiff A E0) := by
    have ⟨I, hsub, ⟨hdisj, hI⟩, hcard⟩ := exists_indep_subset_eq_rank (M.delete E0) A
    rw [← hcard]
    apply card_le_rank M _ hI
    intro e he
    unfold setDiff
    rw [hsub e he]
    cases hE : E0 e
    · rfl
    · rw [hdisj e hE] at he; cases he
  have hle2 : M.rank (setDiff A E0) ≤ (M.delete E0).rank A := by
    have ⟨I, hsub, hI, hcard⟩ := exists_indep_subset_eq_rank M (setDiff A E0)
    rw [← hcard]
    apply card_le_rank (M.delete E0)
    · intro e he; exact (Bool.and_eq_true_iff.mp (hsub e he)).1
    · refine ⟨fun e hE => ?_, hI⟩
      cases hIe : I e
      · rfl
      · have h := (Bool.and_eq_true_iff.mp (hsub e hIe)).2
        rw [hE] at h; cases h
  omega

theorem rank_contract {m : Nat} (M : Matroid m) (E1 : Fin m → Bool) (hE1 : M.Indep E1)
    (A : Fin m → Bool) :
    (M.contract E1 hE1).rank A + setCard E1 = M.rank (setUnion A E1) := by
  have hle1 : (M.contract E1 hE1).rank A + setCard E1 ≤ M.rank (setUnion A E1) := by
    have ⟨I, hsub, ⟨hdisj, hIU⟩, hcard⟩ := exists_indep_subset_eq_rank (M.contract E1 hE1) A
    rw [← hcard]
    have hcu : setCard (setUnion I E1) = setCard I + setCard E1 :=
      setCard_union_of_disj (fun e hIe => by
        cases hE : E1 e
        · rfl
        · rw [hdisj e hE] at hIe; cases hIe)
    rw [← hcu]
    apply card_le_rank M _ hIU
    intro e he
    unfold setUnion at he ⊢
    cases Bool.or_eq_true_iff.mp he with
    | inl hIe => rw [hsub e hIe]; rfl
    | inr hEe => rw [hEe, Bool.or_true]
  have hle2 : M.rank (setUnion A E1) ≤ (M.contract E1 hE1).rank A + setCard E1 := by
    have hE1_sub : setSub E1 (setUnion A E1) := fun e he => by
      unfold setUnion; rw [he, Bool.or_true]
    have ⟨B, hE1B, hBU, hBind, hBcard⟩ := indep_extend_in_set M (setUnion A E1) hE1_sub hE1
    let I : Fin m → Bool := setDiff B E1
    have hIsubA : setSub I A := by
      intro e he
      have ⟨hBe, hnotE⟩ := Bool.and_eq_true_iff.mp he
      have hEe : E1 e = false := by
        cases h1 : E1 e
        · rfl
        · rw [h1] at hnotE; cases hnotE
      have hu := hBU e hBe
      unfold setUnion at hu
      rw [hEe, Bool.or_false] at hu
      exact hu
    have hIdisj : ∀ e, E1 e = true → I e = false := fun e hEe => by
      unfold I setDiff; rw [hEe]; simp
    have hIU_eq_B : ∀ e, setUnion I E1 e = B e := fun e => by
      unfold setUnion I setDiff
      cases hEe : E1 e
      · simp
      · simp [hE1B e hEe]
    have hIU_ind : M.Indep (setUnion I E1) :=
      M.indep_subset (setUnion I E1) B (fun e he => by rw [← hIU_eq_B e]; exact he) hBind
    have hI_le : setCard I ≤ (M.contract E1 hE1).rank A :=
      card_le_rank (M.contract E1 hE1) hIsubA ⟨hIdisj, hIU_ind⟩
    have hcard_eq : setCard I + setCard E1 = setCard B := by
      have hcu := setCard_union_of_disj (A := I) (B := E1) (fun e hIe => by
        cases hEe : E1 e
        · rfl
        · rw [hIdisj e hEe] at hIe; cases hIe)
      rw [← hcu, setCard_congr hIU_eq_B]
    omega
  omega

theorem minor_indep_disj {m : Nat} (M : Matroid m) (E0 E1 : Fin m → Bool)
    (hdisj : ∀ e, E0 e = true → E1 e = false) (hE1 : M.Indep E1)
    {I : Fin m → Bool} (hI : (M.minor E0 E1 hdisj hE1).Indep I) :
    ∀ e, (E0 e = true ∨ E1 e = true) → I e = false := by
  intro e hor
  cases hor with
  | inl hE0 =>
    have hU := hI.2.1 e hE0
    unfold setUnion at hU
    cases hIe : I e
    · rfl
    · rw [hIe, Bool.true_or] at hU; cases hU
  | inr hE1e =>
    exact hI.1 e hE1e

theorem base_lift_minor {m : Nat} (M : Matroid m) (E0 E1 : Fin m → Bool)
    (hdisj : ∀ e, E0 e = true → E1 e = false) (hE1 : M.Indep E1)
    (hrank : M.rank (setCompl E0) = M.rank setUniv)
    {B' : Fin m → Bool} (hB' : (M.minor E0 E1 hdisj hE1).IsBase B') :
    M.IsBase (setUnion B' E1) := by
  have hB'ind : (M.minor E0 E1 hdisj hE1).Indep B' := hB'.1
  have hB'card : setCard B' = (M.minor E0 E1 hdisj hE1).rank setUniv := hB'.2
  have hrc := rank_contract (M.delete E0) E1 ⟨hdisj, hE1⟩ setUniv
  have hrd := rank_delete M E0 (setUnion setUniv E1)
  have hdiff_eq : ∀ e, setDiff (setUnion setUniv E1) E0 e = setCompl E0 e := fun e => by
    unfold setDiff setUnion setUniv setCompl; rfl
  have hminor_rank : (M.minor E0 E1 hdisj hE1).rank setUniv + setCard E1 = M.rank setUniv := by
    unfold minor
    rw [hrc, hrd, rank_congr M hdiff_eq, hrank]
  have hcu : setCard (setUnion B' E1) = setCard B' + setCard E1 :=
    setCard_union_of_disj (fun e hBe => by
      cases hEe : E1 e
      · rfl
      · rw [hB'ind.1 e hEe] at hBe; cases hBe)
  exact ⟨hB'ind.2.2, by omega⟩

end Matroid

/-! ## 4. Submodular Minimizer Lattice (for Lemma 5.1) -/

theorem exists_max_minimizer_submod {m : Nat} (f : (Fin m → Bool) → Nat)
    (hsub : ∀ A B, f (setInter A B) + f (setUnion A B) ≤ f A + f B) :
    ∃ Bmax : Fin m → Bool,
      (∀ B, f Bmax ≤ f B) ∧ (∀ B, f B = f Bmax → setSub B Bmax) := by
  have ⟨fmin, ⟨B0, hB0⟩, hfmin⟩ :=
    exists_min_nat (fun k => ∃ B : Fin m → Bool, f B = k) ⟨f setEmpty, setEmpty, rfl⟩
  have hle_all : ∀ B : Fin m → Bool, fmin ≤ f B := by
    intro B
    cases Nat.lt_or_ge (f B) fmin with
    | inl hlt => exact absurd ⟨B, rfl⟩ (hfmin (f B) hlt)
    | inr hge => exact hge
  have ⟨Bmax, hBmax_min, hBmax_card⟩ :=
    exists_max_of_bounded (fun B : Fin m → Bool => f B = fmin) setCard m
      ⟨B0, hB0⟩ (fun B _ => setCard_le_n B)
  refine ⟨Bmax, fun B => by rw [hBmax_min]; exact hle_all B, ?_⟩
  intro B hBeq
  have hBmin : f B = fmin := hBeq.trans hBmax_min
  have h1 := hle_all (setInter Bmax B)
  have h2 := hle_all (setUnion Bmax B)
  have h3 := hsub Bmax B
  have hunion_min : f (setUnion Bmax B) = fmin := by omega
  have hcard_le : setCard (setUnion Bmax B) ≤ setCard Bmax := hBmax_card _ hunion_min
  intro e hBe
  cases hBm : Bmax e with
  | true => rfl
  | false =>
    exfalso
    have hsub_u : setSub Bmax (setUnion Bmax B) := fun x hx => by
      unfold setUnion; rw [hx]; rfl
    have hlt := setCard_lt hsub_u ⟨e, by unfold setUnion; rw [hBe, Bool.or_true], hBm⟩
    omega

/-! ## 5. Polymatroid Polytopes, Greedy Dominance `(EU)`, and Base Extension -/

def InIndepPolytope {m : Nat} (M : Matroid m) (y : Fin m → Q) : Prop :=
  (∀ e : Fin m, (0 : Q) ≤ y e) ∧
  (∀ A : Fin m → Bool, sumSubsetQ y A ≤ Q.ofNat (M.rank A))

def InBasePolytope {m : Nat} (M : Matroid m) (y : Fin m → Q) : Prop :=
  InIndepPolytope M y ∧ sumFinQ m y = Q.ofNat (M.rank setUniv)

theorem tight_inter_union {m : Nat} {M : Matroid m} {y : Fin m → Q}
    (hy : InIndepPolytope M y) {A B : Fin m → Bool}
    (hA : sumSubsetQ y A = Q.ofNat (M.rank A))
    (hB : sumSubsetQ y B = Q.ofNat (M.rank B)) :
    sumSubsetQ y (setInter A B) = Q.ofNat (M.rank (setInter A B)) ∧
    sumSubsetQ y (setUnion A B) = Q.ofNat (M.rank (setUnion A B)) := by
  have hI_le : sumSubsetQ y (setInter A B) ≤ Q.ofNat (M.rank (setInter A B)) :=
    hy.2 (setInter A B)
  have hU_le : sumSubsetQ y (setUnion A B) ≤ Q.ofNat (M.rank (setUnion A B)) :=
    hy.2 (setUnion A B)
  have hmod := sumSubsetQ_modular y A B
  have hsub : Q.ofNat (M.rank (setInter A B)) + Q.ofNat (M.rank (setUnion A B)) ≤
              Q.ofNat (M.rank A) + Q.ofNat (M.rank B) := by
    rw [← Q.ofNat_add, ← Q.ofNat_add]
    exact Q.ofNat_le_ofNat.mpr (M.rank_submod A B)
  rw [← hA, ← hB, ← hmod] at hsub
  constructor
  · apply Q.le_antisymm hI_le
    have h3 : Q.ofNat (M.rank (setInter A B)) + sumSubsetQ y (setUnion A B) ≤
              sumSubsetQ y (setInter A B) + sumSubsetQ y (setUnion A B) :=
      Q.le_trans (Q.add_le_add_left hU_le _) hsub
    have h4 := Q.add_le_add_right h3 (-sumSubsetQ y (setUnion A B))
    rw [Q.add_assoc, Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_zero] at h4
    exact h4
  · apply Q.le_antisymm hU_le
    have h3 : sumSubsetQ y (setInter A B) + Q.ofNat (M.rank (setUnion A B)) ≤
              sumSubsetQ y (setInter A B) + sumSubsetQ y (setUnion A B) :=
      Q.le_trans (Q.add_le_add_right hI_le _) hsub
    have h4 := Q.add_le_add_left h3 (-sumSubsetQ y (setInter A B))
    rw [← Q.add_assoc, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, Q.zero_add] at h4
    exact h4

theorem inBasePolytope_minor {m : Nat} {M : Matroid m} {x : Fin m → Q}
    (hx : InBasePolytope M x) :
    let E0 : Fin m → Bool := fun e => decide (x e = 0)
    let E1 : Fin m → Bool := fun e => decide (x e = 1)
    ∃ (hdisj : ∀ e, E0 e = true → E1 e = false) (hE1 : M.Indep E1),
      M.rank (setCompl E0) = M.rank setUniv ∧
      InBasePolytope (M.minor E0 E1 hdisj hE1)
        (fun e => if E0 e || E1 e then 0 else x e) := by
  intro E0 E1
  have hdisj : ∀ e, E0 e = true → E1 e = false := by
    intro e h0
    have hx0 : x e = 0 := of_decide_eq_true h0
    cases h1 : E1 e
    · rfl
    · have hx1 : x e = 1 := of_decide_eq_true h1
      exact absurd (hx0.symm.trans hx1) Q.zero_ne_one
  have hsum_E1 : sumSubsetQ x E1 = Q.ofNat (setCard E1) := by
    rw [← sumSubsetQ_ones E1]
    apply sumSubsetQ_congr
    intro e
    cases h1 : E1 e
    · rfl
    · simp [of_decide_eq_true h1]
  have hE1 : M.Indep E1 := by
    apply (M.rank_eq_card_iff_indep E1).mp
    have h1 := M.rank_le_card E1
    have h2 : setCard E1 ≤ M.rank E1 := by
      apply Q.ofNat_le_ofNat.mp
      rw [← hsum_E1]
      exact hx.1.2 E1
    omega
  have hsum_compl : sumSubsetQ x (setCompl E0) = sumFinQ m x := by
    have hE0_zero : sumSubsetQ x E0 = 0 := by
      unfold sumSubsetQ
      refine Eq.trans ?_ (sumFinQ_zero m)
      apply sumFinQ_congr
      intro e
      cases h0 : E0 e
      · rfl
      · simp [of_decide_eq_true h0]
    have hc := sumSubsetQ_compl x E0
    rw [hE0_zero, Q.zero_add] at hc
    exact hc
  have hrank : M.rank (setCompl E0) = M.rank setUniv := by
    have h1 := M.rank_mono (setSub_univ (setCompl E0))
    have h2 : M.rank setUniv ≤ M.rank (setCompl E0) := by
      apply Q.ofNat_le_ofNat.mp
      rw [← hx.2, ← hsum_compl]
      exact hx.1.2 (setCompl E0)
    omega
  refine ⟨hdisj, hE1, hrank, ⟨?_, ?_⟩, ?_⟩
  · intro e
    dsimp only
    cases (E0 e || E1 e)
    · exact hx.1.1 e
    · exact Q.le_refl 0
  · intro A
    let x' : Fin m → Q := fun e => if E0 e || E1 e then 0 else x e
    let A' : Fin m → Bool := setDiff (setDiff A E0) E1
    have hx'A : sumSubsetQ x' A = sumSubsetQ x A' := by
      apply sumSubsetQ_congr
      intro e
      dsimp only [x', A', setDiff]
      have hbool : ∀ a b c : Bool,
          (if a = true then if (b || c) = true then (0 : Q) else x e else 0) =
          (if (a && !b && !c) = true then x e else 0) := by
        intro a b c; cases a <;> cases b <;> cases c <;> rfl
      exact hbool (A e) (E0 e) (E1 e)
    have hadd : sumSubsetQ x A' + sumSubsetQ x E1 = sumSubsetQ x (setUnion A' E1) := by
      have hmod := sumSubsetQ_modular x A' E1
      have hinter : sumSubsetQ x (setInter A' E1) = 0 := by
        rw [← sumSubsetQ_empty x]
        apply sumSubsetQ_congr
        intro e
        dsimp only [A', setInter, setDiff, setEmpty]
        have hbool : ∀ a b c : Bool,
            (if (a && !b && !c && c) = true then x e else (0 : Q)) =
            (if false = true then x e else 0) := by
          intro a b c; cases a <;> cases b <;> cases c <;> rfl
        exact hbool (A e) (E0 e) (E1 e)
      rw [hinter, Q.zero_add] at hmod
      exact hmod.symm
    have hU_eq : ∀ e, setUnion A' E1 e = setDiff (setUnion A E1) E0 e := by
      intro e
      dsimp only [A', setUnion, setDiff]
      cases hE0 : E0 e
      · have hbool : ∀ a c : Bool, (a && !false && !c || c) = ((a || c) && !false) := by
          intro a c; cases a <;> cases c <;> rfl
        exact hbool (A e) (E1 e)
      · rw [hdisj e hE0]; simp
    have hrc := Matroid.rank_contract (M.delete E0) E1 ⟨hdisj, hE1⟩ A
    have hrd := Matroid.rank_delete M E0 (setUnion A E1)
    have hminor_rk : (M.minor E0 E1 hdisj hE1).rank A + setCard E1 =
        M.rank (setUnion A' E1) := by
      unfold Matroid.minor
      rw [hrc, hrd, M.rank_congr hU_eq]
    have hle : sumSubsetQ x' A + Q.ofNat (setCard E1) ≤
               Q.ofNat ((M.minor E0 E1 hdisj hE1).rank A) + Q.ofNat (setCard E1) := by
      rw [hx'A, ← Q.ofNat_add, hminor_rk, ← hsum_E1, hadd]
      exact hx.1.2 (setUnion A' E1)
    have hsub := Q.add_le_add_right hle (-Q.ofNat (setCard E1))
    rw [Q.add_assoc, Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_zero] at hsub
    exact hsub
  · let x' : Fin m → Q := fun e => if E0 e || E1 e then 0 else x e
    have htot : sumFinQ m x' + sumSubsetQ x E1 = sumFinQ m x := by
      rw [← hsum_compl]
      unfold sumSubsetQ setCompl
      rw [← sumFinQ_add]
      apply sumFinQ_congr
      intro e
      dsimp only [x']
      cases h0 : E0 e
      · cases h1 : E1 e
        · simp [Q.add_zero]
        · simp [Q.zero_add]
      · rw [hdisj e h0]
        simp [Q.add_zero]
    have hrc := Matroid.rank_contract (M.delete E0) E1 ⟨hdisj, hE1⟩ setUniv
    have hrd := Matroid.rank_delete M E0 (setUnion setUniv E1)
    have hdiff_eq : ∀ e, setDiff (setUnion setUniv E1) E0 e = setCompl E0 e := fun e => by
      unfold setDiff setUnion setUniv setCompl; rfl
    have hminor_rk : (M.minor E0 E1 hdisj hE1).rank setUniv + setCard E1 = M.rank setUniv := by
      unfold Matroid.minor
      rw [hrc, hrd, M.rank_congr hdiff_eq, hrank]
    have heq : sumFinQ m x' + Q.ofNat (setCard E1) =
               Q.ofNat ((M.minor E0 E1 hdisj hE1).rank setUniv) + Q.ofNat (setCard E1) := by
      rw [← Q.ofNat_add, hminor_rk, ← hsum_E1, htot, hx.2]
    have hsub := congrArg (· + (-Q.ofNat (setCard E1))) heq
    rw [Q.add_assoc, Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_zero] at hsub
    exact hsub

private theorem greedy_step {m : Nat} (M : Matroid m) (z : Fin m → Q)
    (y : Fin m → Q) (hy : InIndepPolytope M y) (hle : ∀ e, y e ≤ z e) (e0 : Fin m) :
    ∃ y' : Fin m → Q,
      InIndepPolytope M y' ∧
      (∀ e, y e ≤ y' e) ∧
      (∀ e, y' e ≤ z e) ∧
      (y' e0 = z e0 ∨ ∃ T : Fin m → Bool, T e0 = true ∧ sumSubsetQ y' T = Q.ofNat (M.rank T)) := by
  have ⟨T0, hT0e, hT0min⟩ :=
    exists_min_subset_Q
      (fun A : Fin m → Bool => A e0 = true)
      (fun A => Q.ofNat (M.rank A) - sumSubsetQ y A)
      ⟨fun x => x == e0, beq_self_eq_true e0⟩
  let slack : Q := Q.ofNat (M.rank T0) - sumSubsetQ y T0
  let δ : Q := Q.min (z e0 - y e0) slack
  have hδ_nonneg : (0 : Q) ≤ δ :=
    Q.le_min (Q.sub_nonneg.mpr (hle e0)) (Q.sub_nonneg.mpr (hy.2 T0))
  let y' : Fin m → Q := fun e => if e = e0 then y e + δ else y e
  have hy_le_y' : ∀ e, y e ≤ y' e := by
    intro e
    dsimp only [y']
    split
    · have h := Q.add_le_add_left hδ_nonneg (y e)
      rw [Q.add_zero] at h
      exact h
    · exact Q.le_refl (y e)
  have hy'_le_z : ∀ e, y' e ≤ z e := by
    intro e
    dsimp only [y']
    split
    · next he =>
      subst he
      have h1 := Q.add_le_add_left (Q.min_le_left (z e - y e) slack) (y e)
      rw [Q.add_comm (y e) (z e - y e), Q.sub_add_cancel] at h1
      exact h1
    · exact hle e
  have hy'_indep : InIndepPolytope M y' := by
    refine ⟨fun e => Q.le_trans (hy.1 e) (hy_le_y' e), fun A => ?_⟩
    cases hAe : A e0 with
    | false =>
      rw [sumSubsetQ_update_false y e0 δ hAe]
      exact hy.2 A
    | true =>
      rw [sumSubsetQ_update_true y e0 δ hAe]
      have hδ_le_A : δ ≤ Q.ofNat (M.rank A) - sumSubsetQ y A :=
        Q.le_trans (Q.min_le_right _ _) (hT0min A hAe)
      have h1 := Q.add_le_add_left hδ_le_A (sumSubsetQ y A)
      rw [Q.add_comm (sumSubsetQ y A) (Q.ofNat (M.rank A) - sumSubsetQ y A),
          Q.sub_add_cancel] at h1
      exact h1
  refine ⟨y', hy'_indep, hy_le_y', hy'_le_z, ?_⟩
  cases Q.min_eq_left_or_right (z e0 - y e0) slack with
  | inl hleft =>
    left
    dsimp only [y']
    simp only [↓reduceIte]
    change y e0 + δ = z e0
    dsimp only [δ]
    rw [hleft, Q.add_comm, Q.sub_add_cancel]
  | inr hright =>
    right
    refine ⟨T0, hT0e, ?_⟩
    rw [sumSubsetQ_update_true y e0 δ hT0e]
    change sumSubsetQ y T0 + δ = Q.ofNat (M.rank T0)
    dsimp only [δ]
    rw [hright]
    dsimp only [slack]
    rw [Q.add_comm, Q.sub_add_cancel]

private theorem greedy_fold {m : Nat} (M : Matroid m) (z : Fin m → Q) :
    ∀ (l : List (Fin m)) (y0 : Fin m → Q),
      InIndepPolytope M y0 → (∀ e, y0 e ≤ z e) →
      ∃ y : Fin m → Q,
        InIndepPolytope M y ∧
        (∀ e, y0 e ≤ y e) ∧
        (∀ e, y e ≤ z e) ∧
        (∀ e ∈ l, y e = z e ∨ ∃ T : Fin m → Bool, T e = true ∧ sumSubsetQ y T = Q.ofNat (M.rank T))
  | [], y0, hy0, hle =>
    ⟨y0, hy0, fun _ => Q.le_refl _, hle, fun _ h => absurd h (by simp)⟩
  | e0 :: rest, y0, hy0, hle => by
    have ⟨y1, hy1, h01, h1z, he0⟩ := greedy_step M z y0 hy0 hle e0
    have ⟨y, hy, h1y, hyz, hrest⟩ := greedy_fold M z rest y1 hy1 h1z
    refine ⟨y, hy, fun e => Q.le_trans (h01 e) (h1y e), hyz, fun e he => ?_⟩
    cases he with
    | head =>
      cases he0 with
      | inl hsat =>
        left
        apply Q.le_antisymm (hyz e0)
        rw [← hsat]
        exact h1y e0
      | inr htight =>
        right
        have ⟨T, hTe, hTeq⟩ := htight
        refine ⟨T, hTe, Q.le_antisymm (hy.2 T) ?_⟩
        rw [← hTeq]
        exact sumSubsetQ_mono h1y T
    | tail _ he' => exact hrest e he'

private theorem union_all_tight_in_list {m : Nat} (M : Matroid m) {y : Fin m → Q}
    (hy : InIndepPolytope M y) :
    ∀ (ls : List (Fin m → Bool)),
      ∃ A : Fin m → Bool,
        sumSubsetQ y A = Q.ofNat (M.rank A) ∧
        ∀ T ∈ ls, sumSubsetQ y T = Q.ofNat (M.rank T) → setSub T A
  | [] =>
    ⟨setEmpty, by rw [sumSubsetQ_empty, M.rank_empty, Q.ofNat_zero],
      fun _ h => absurd h (by simp)⟩
  | T :: ts => by
    have ⟨A', hA'eq, hA'sub⟩ := union_all_tight_in_list M hy ts
    cases Classical.em (sumSubsetQ y T = Q.ofNat (M.rank T)) with
    | inl hTeq =>
      refine ⟨setUnion T A', (tight_inter_union hy hTeq hA'eq).2, fun B hB hBeq => ?_⟩
      cases hB with
      | head => intro e he; unfold setUnion; rw [he]; rfl
      | tail _ hB' =>
        intro e he
        unfold setUnion
        rw [hA'sub B hB' hBeq e he, Bool.or_true]
    | inr hnT =>
      refine ⟨A', hA'eq, fun B hB hBeq => ?_⟩
      cases hB with
      | head => exact absurd hBeq hnT
      | tail _ hB' => exact hA'sub B hB' hBeq

theorem polymatroid_greedy_dominance {m : Nat} (M : Matroid m)
    (y0 z : Fin m → Q) (hy0 : InIndepPolytope M y0) (hle : ∀ e : Fin m, y0 e ≤ z e) :
    ∃ (y : Fin m → Q) (A : Fin m → Bool),
      InIndepPolytope M y ∧ (∀ e : Fin m, y0 e ≤ y e) ∧ (∀ e : Fin m, y e ≤ z e) ∧
      sumSubsetQ y A = Q.ofNat (M.rank A) ∧ (∀ e : Fin m, A e = false → y e = z e) ∧
      sumFinQ m y = Q.ofNat (M.rank A) + sumSubsetQ z (setCompl A) := by
  have ⟨y, hy, h0y, hyz, hall⟩ := greedy_fold M z (List.finRange m) y0 hy0 hle
  have ⟨A, hAeq, hAmax⟩ := union_all_tight_in_list M hy (allSubsets m)
  have hcompl_eq : ∀ e : Fin m, A e = false → y e = z e := by
    intro e hAe
    cases hall e (mem_finRange e) with
    | inl hsat => exact hsat
    | inr htight =>
      exfalso
      have ⟨T, hTe, hTeq⟩ := htight
      have hTA := hAmax T (mem_allSubsets m T) hTeq e hTe
      rw [hAe] at hTA
      cases hTA
  have hsum_compl : sumSubsetQ y (setCompl A) = sumSubsetQ z (setCompl A) := by
    apply sumSubsetQ_congr
    intro e
    unfold setCompl
    cases hAe : A e
    · simp [hcompl_eq e hAe]
    · simp
  have htot : sumFinQ m y = Q.ofNat (M.rank A) + sumSubsetQ z (setCompl A) := by
    rw [← sumSubsetQ_compl y A, hAeq, hsum_compl]
  exact ⟨y, A, hy, h0y, hyz, hAeq, hcompl_eq, htot⟩

theorem polymatroid_dominance {m : Nat} (M : Matroid m)
    (z : Fin m → Q) (hz : ∀ e : Fin m, (0 : Q) ≤ z e) :
    ∃ (y1 : Fin m → Q) (A : Fin m → Bool),
      InIndepPolytope M y1 ∧ (∀ e : Fin m, y1 e ≤ z e) ∧
      sumFinQ m y1 = Q.ofNat (M.rank A) + sumSubsetQ z (setCompl A) ∧
      (∀ y', InIndepPolytope M y' → (∀ e, y' e ≤ z e) → sumFinQ m y' ≤ sumFinQ m y1) := by
  have hy0 : InIndepPolytope M (fun _ => 0) :=
    ⟨fun _ => Q.le_refl 0, fun A => by
      have h0 : sumSubsetQ (fun _ : Fin m => (0 : Q)) A = 0 := by
        unfold sumSubsetQ
        refine Eq.trans ?_ (sumFinQ_zero m)
        apply sumFinQ_congr
        intro e; cases A e <;> rfl
      rw [h0]
      exact Q.ofNat_nonneg _⟩
  have ⟨y1, A, hy1, _, hy1z, _, _, htot⟩ := polymatroid_greedy_dominance M (fun _ => 0) z hy0 hz
  refine ⟨y1, A, hy1, hy1z, htot, fun y' hy' hy'z => ?_⟩
  rw [htot, ← sumSubsetQ_compl y' A]
  exact Q.add_le_add (hy'.2 A) (sumSubsetQ_mono hy'z (setCompl A))

theorem polymatroid_base_extend {m : Nat} (M : Matroid m)
    {y1 : Fin m → Q} (hy1 : InIndepPolytope M y1) :
    ∃ y : Fin m → Q,
      InBasePolytope M y ∧ (∀ e : Fin m, y1 e ≤ y e) ∧
      sumFinQ m (fun e => y e - y1 e) = Q.ofNat (M.rank setUniv) - sumFinQ m y1 := by
  have hy1_le_1 : ∀ e : Fin m, y1 e ≤ (1 : Q) := by
    intro e
    have h1 := hy1.2 (fun x => x == e)
    rw [sumSubsetQ_singleton] at h1
    have h2 : M.rank (fun x => x == e) ≤ 1 := by
      have hr := M.rank_le_card (fun x => x == e)
      rw [setCard_singleton] at hr
      exact hr
    exact Q.le_trans h1 (Q.ofNat_le_ofNat.mpr h2)
  have ⟨y, A, hy, h1y, _, _, _, htot⟩ :=
    polymatroid_greedy_dominance M y1 (fun _ => (1 : Q)) hy1 hy1_le_1
  have hsum_univ : sumFinQ m y = Q.ofNat (M.rank setUniv) := by
    apply Q.le_antisymm
    · rw [← sumSubsetQ_univ y]; exact hy.2 setUniv
    · rw [htot, sumSubsetQ_ones (setCompl A), ← Q.ofNat_add]
      apply Q.ofNat_le_ofNat.mpr
      have hsub := M.rank_submod A (setCompl A)
      have hinter : ∀ e, setInter A (setCompl A) e = setEmpty e := fun e => by
        unfold setInter setCompl setEmpty; cases A e <;> rfl
      have hunion : ∀ e, setUnion A (setCompl A) e = setUniv e := fun e => by
        unfold setUnion setCompl setUniv; cases A e <;> rfl
      rw [M.rank_congr hinter, M.rank_congr hunion, M.rank_empty] at hsub
      have hrc := M.rank_le_card (setCompl A)
      omega
  refine ⟨y, ⟨hy, hsum_univ⟩, h1y, ?_⟩
  rw [sumFinQ_sub, hsum_univ]

end Kriesell
