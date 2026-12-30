/-
  work/WS1_ClaimC_Step51_Proto.lean
  Exact arithmetic library (Int + Q) and Step 5.1 structural theorems on `ChildAtomInstance`
  for Claim C (`LowerCase`: `26 ≤ k`, odd `L`, `124 * k ≤ 25 * L`, `L < 5 * k`),
  following Replacement Section 5 of `reference/simplified_proof_v1.md`.

  Imports ONLY `Kriesell.AtomDecomp` and `Kriesell.Rat` (pure Lean 4.37.0 core:
  ZERO Mathlib, ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`).
-/

import Kriesell.AtomDecomp
import Kriesell.Rat

namespace Kriesell

open KriesellPilot

/-! ## Section 1: `LowerCaseParams`, `Int` Quadratic Engine, and `qOfInt` Bridge -/

/-- Claim C `LowerCase` parameter regime: `26 ≤ k`, odd `L`, `124 * k ≤ 25 * L`, and `L < 5 * k`. -/
structure LowerCaseParams (k L : Nat) : Prop where
  hk : 26 ≤ k
  hodd : L % 2 = 1
  hlow : 124 * k ≤ 25 * L
  hhigh : L < 5 * k

namespace LowerCaseParams

theorem L_ge_129 {k L : Nat} (hp : LowerCaseParams k L) : 129 ≤ L := by
  have := hp.hk; have := hp.hlow; omega

theorem L_pos {k L : Nat} (hp : LowerCaseParams k L) : 0 < L := by
  have := hp.L_ge_129; omega

theorem k_pos {k L : Nat} (hp : LowerCaseParams k L) : 0 < k := by
  have := hp.hk; omega

theorem four_k_add24_lt_L {k L : Nat} (hp : LowerCaseParams k L) : 4 * k + 24 < L := by
  have := hp.hk; have := hp.hlow; omega

theorem four_k_lt_L {k L : Nat} (hp : LowerCaseParams k L) : 4 * k < L := by
  have := hp.four_k_add24_lt_L; omega

theorem three_k_lt_L {k L : Nat} (hp : LowerCaseParams k L) : 3 * k < L := by
  have := hp.four_k_lt_L; omega

theorem delta_exists {k L : Nat} (hp : LowerCaseParams k L) :
    ∃ δ : Nat, 25 * L = 124 * k + δ ∧ δ + 25 ≤ k := by
  refine ⟨25 * L - 124 * k, ?_, ?_⟩
  · have := hp.hlow; omega
  · have := hp.hlow; have := hp.hhigh; omega

end LowerCaseParams

/-! ### Private `Int` Nonlinear & Bilinear Helpers (Pure `Init`) -/

private theorem natCast_add_c5 (m n : Nat) :
    ((m + n : Nat) : Int) = (m : Int) + (n : Int) := rfl

private theorem natCast_mul_c5 (m n : Nat) :
    ((m * n : Nat) : Int) = (m : Int) * (n : Int) := rfl

private theorem i_mc (a b c x : Int) (h : a * b = c) : a * (b * x) = c * x := by
  rw [← Int.mul_assoc, h]

private theorem i_m1r (a x y : Int) : x * (a * y) = a * (x * y) := by
  rw [← Int.mul_assoc, Int.mul_comm x a, Int.mul_assoc]

private theorem i_m1rs (a x y : Int) : x * (a * y) = a * (y * x) := by
  rw [Int.mul_comm x (a * y), Int.mul_assoc]

private theorem i_m2 (a b c x y : Int) (h : a * b = c) :
    (a * x) * (b * y) = c * (x * y) := by
  rw [Int.mul_assoc a x (b * y), Int.mul_comm x (b * y),
      Int.mul_assoc b y x, Int.mul_comm y x, ← Int.mul_assoc a b (x * y), h]

private theorem i_m2s (a b c x y : Int) (h : a * b = c) :
    (a * x) * (b * y) = c * (y * x) := by
  rw [i_m2 a b c x y h, Int.mul_comm x y]

private theorem i_mc_xy (a b c x y : Int) (h : a * b = c) :
    a * (b * x) * y = c * (x * y) := by
  rw [← Int.mul_assoc a b x, h, Int.mul_assoc]

private theorem i_2L_sub_4k (k L : Int) :
    2 * L * (L - 4 * k) = 2 * (L * L) - 8 * (k * L) := by
  rw [Int.mul_sub, Int.mul_assoc 2, i_m2s 2 4 8 L k (by omega)]

private theorem int_mul_pos_c5 {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have ha' : ((a.natAbs : Nat) : Int) = a := by omega
  have hb' : ((b.natAbs : Nat) : Int) = b := by omega
  have hmn : 0 < a.natAbs * b.natAbs := Nat.mul_pos (by omega) (by omega)
  rw [← ha', ← hb', ← natCast_mul_c5]
  omega

private theorem int_mul_nonneg_c5 {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0; rw [Int.zero_mul]; omega
  · by_cases hb0 : b = 0
    · subst hb0; rw [Int.mul_zero]; omega
    · have := int_mul_pos_c5 (by omega : 0 < a) (by omega : 0 < b); omega

private theorem int_mul_le_mul_of_nonneg_right_c5 {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h := int_mul_nonneg_c5 (by omega : 0 ≤ b - a) hc
  rw [Int.sub_mul] at h; omega

private theorem int_mul_le_mul_of_nonneg_left_c5 {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  rw [Int.mul_comm c a, Int.mul_comm c b]
  exact int_mul_le_mul_of_nonneg_right_c5 hab hc

private theorem int_mul_lt_mul_of_pos_left_c5 {a b c : Int} (hab : a < b) (hc : 0 < c) :
    c * a < c * b := by
  have h := int_mul_pos_c5 hc (by omega : 0 < b - a)
  rw [Int.mul_sub] at h; omega

private theorem int_mul_lt_mul_of_pos_right_c5 {a b c : Int} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact int_mul_lt_mul_of_pos_left_c5 hab hc

private theorem sq_124k_add_d (k δ : Int) :
    (124 * k + δ) * (124 * k + δ) = 15376 * (k * k) + 248 * (k * δ) + δ * δ := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add,
      i_m2 124 124 15376 k k (by omega), Int.mul_assoc 124 k δ, i_m1rs 124 δ k]
  omega

private theorem k_mul_124k_add_d (k δ : Int) :
    k * (124 * k + δ) = 124 * (k * k) + k * δ := by
  rw [Int.mul_add, i_m1r 124 k k]

private theorem scale625_LL (L : Int) : 625 * (L * L) = (25 * L) * (25 * L) :=
  (i_m2 25 25 625 L L (by omega)).symm

private theorem scale625_kL (k L : Int) : 625 * (k * L) = 25 * (k * (25 * L)) := by
  rw [i_m1r 25 k L, i_mc 25 25 625 (k * L) (by omega)]

private theorem scale25_sq_LL (L : Int) : 25 * (25 * (L * L)) = (25 * L) * (25 * L) := by
  rw [i_mc 25 25 625 (L * L) (by omega), scale625_LL]

private theorem int_delta_of_params {k L : Nat} (hp : LowerCaseParams k L) :
    ∃ δ : Int, 0 ≤ δ ∧ 25 * (L : Int) = 124 * (k : Int) + δ ∧
      0 ≤ δ * δ ∧ 26 * δ ≤ (k : Int) * δ ∧ 26 * (k : Int) ≤ (k : Int) * (k : Int) := by
  have ⟨d, hd, _⟩ := hp.delta_exists
  refine ⟨(d : Int), by omega, by omega,
    int_mul_nonneg_c5 (by omega) (by omega),
    int_mul_le_mul_of_nonneg_right_c5 (by have := hp.hk; omega) (by omega),
    int_mul_le_mul_of_nonneg_right_c5 (by have := hp.hk; omega) (by omega)⟩

/-! ### Public `qOfInt : Int → Q` Homomorphism (Built Purely from Public `Kriesell.Q` API) -/

/-- Order-preserving ring homomorphism `Int → Q` using only the public `Q.ofNat` / `Neg` API. -/
def qOfInt (z : Int) : Q :=
  if 0 ≤ z then Q.ofNat z.natAbs else -Q.ofNat z.natAbs

theorem qOfInt_ofNat (n : Nat) : qOfInt (n : Int) = Q.ofNat n := by
  unfold qOfInt
  have h : (0 : Int) ≤ (n : Int) := by omega
  have habs : ((n : Int)).natAbs = n := by omega
  simp only [h, ↓reduceIte, habs]

theorem qOfInt_zero : qOfInt 0 = 0 := qOfInt_ofNat 0

theorem qOfInt_one : qOfInt 1 = 1 := qOfInt_ofNat 1

theorem qOfInt_two : qOfInt (2 : Int) = Q.ofNat 2 := qOfInt_ofNat 2

theorem qOfInt_neg (z : Int) : qOfInt (-z) = -qOfInt z := by
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : (-0 : Int) = 0 := rfl
    rw [h0, qOfInt_zero, Q.neg_zero]
  · unfold qOfInt
    have habs : (-z).natAbs = z.natAbs := by omega
    by_cases hpos : 0 ≤ z
    · have hn : ¬ ((0 : Int) ≤ -z) := by omega
      simp only [hpos, hn, ↓reduceIte, habs]
    · have hp : (0 : Int) ≤ -z := by omega
      simp only [hpos, hp, ↓reduceIte, habs, Q.neg_neg]

theorem qOfInt_add (a b : Int) : qOfInt (a + b) = qOfInt a + qOfInt b := by
  have hnat_sub : ∀ (x y : Nat), qOfInt ((x : Int) - (y : Int)) = Q.ofNat x - Q.ofNat y := by
    intro x y
    by_cases hle : y ≤ x
    · have hnn : (0 : Int) ≤ (x : Int) - (y : Int) := by omega
      have habs : ((x : Int) - (y : Int)).natAbs = x - y := by omega
      unfold qOfInt
      simp only [hnn, ↓reduceIte, habs, Q.ofNat_sub hle]
    · have hnn : ¬ ((0 : Int) ≤ (x : Int) - (y : Int)) := by omega
      have habs : ((x : Int) - (y : Int)).natAbs = y - x := by omega
      unfold qOfInt
      simp only [hnn, ↓reduceIte, habs, Q.ofNat_sub (by omega : x ≤ y)]
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      have hflip : -(Q.ofNat y + -Q.ofNat x) = Q.ofNat x + -Q.ofNat y := by
        have h1 : (Q.ofNat x + -Q.ofNat y) + (Q.ofNat y + -Q.ofNat x) = 0 := by
          rw [Q.add_assoc, ← Q.add_assoc (-Q.ofNat y), Q.neg_add_cancel, Q.zero_add, Q.add_neg_cancel]
        have h2 := congrArg (· + -(Q.ofNat y + -Q.ofNat x)) h1
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.zero_add] at h2
        exact h2.symm
      exact hflip
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have hsum : 0 ≤ a + b := by omega
      have habs : (a + b).natAbs = a.natAbs + b.natAbs := by omega
      unfold qOfInt
      simp only [ha, hb, hsum, ↓reduceIte, habs, Q.ofNat_add]
    · have hrew : a + b = (a.natAbs : Int) - (b.natAbs : Int) := by omega
      rw [hrew, hnat_sub]
      unfold qOfInt
      simp only [ha, hb, ↓reduceIte, Q.sub_eq_add_neg]
  · by_cases hb : 0 ≤ b
    · have hrew : a + b = (b.natAbs : Int) - (a.natAbs : Int) := by omega
      rw [hrew, hnat_sub]
      unfold qOfInt
      simp only [ha, hb, ↓reduceIte, Q.sub_eq_add_neg, Q.add_comm]
    · have hneg : ¬ (0 ≤ a + b) := by omega
      have habs : (a + b).natAbs = a.natAbs + b.natAbs := by omega
      unfold qOfInt
      simp only [ha, hb, hneg, ↓reduceIte, habs, Q.ofNat_add]
      have h1 : (-Q.ofNat a.natAbs + -Q.ofNat b.natAbs) + (Q.ofNat a.natAbs + Q.ofNat b.natAbs) = 0 := by
        rw [Q.add_assoc, Q.add_comm (-Q.ofNat b.natAbs),
            Q.add_assoc (Q.ofNat a.natAbs) (Q.ofNat b.natAbs) (-Q.ofNat b.natAbs),
            Q.add_neg_cancel, Q.add_zero, Q.neg_add_cancel]
      have h2 := congrArg (· + -(Q.ofNat a.natAbs + Q.ofNat b.natAbs)) h1
      rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.zero_add] at h2
      exact h2.symm

theorem qOfInt_sub (a b : Int) : qOfInt (a - b) = qOfInt a - qOfInt b := by
  have h : a - b = a + (-b) := by omega
  rw [h, qOfInt_add, qOfInt_neg, Q.sub_eq_add_neg]

theorem qOfInt_mul (a b : Int) : qOfInt (a * b) = qOfInt a * qOfInt b := by
  have hnat_mul : ∀ (x y : Nat), qOfInt ((x : Int) * (y : Int)) = Q.ofNat x * Q.ofNat y := by
    intro x y
    rw [← natCast_mul_c5, qOfInt_ofNat, Q.ofNat_mul]
  by_cases ha : 0 ≤ a
  · have ha' : a = (a.natAbs : Int) := by omega
    by_cases hb : 0 ≤ b
    · have hb' : b = (b.natAbs : Int) := by omega
      rw [ha', hb', hnat_mul, qOfInt_ofNat, qOfInt_ofNat]
    · have hb' : b = -(b.natAbs : Int) := by omega
      rw [ha', hb', Int.mul_neg, qOfInt_neg, hnat_mul, qOfInt_ofNat, qOfInt_neg, qOfInt_ofNat, Q.mul_neg]
  · have ha' : a = -(a.natAbs : Int) := by omega
    by_cases hb : 0 ≤ b
    · have hb' : b = (b.natAbs : Int) := by omega
      rw [ha', hb', Int.neg_mul, qOfInt_neg, hnat_mul, qOfInt_neg, qOfInt_ofNat, qOfInt_ofNat, Q.neg_mul]
    · have hb' : b = -(b.natAbs : Int) := by omega
      have hnn : -(-((a.natAbs : Int) * (b.natAbs : Int))) = (a.natAbs : Int) * (b.natAbs : Int) := by omega
      rw [ha', hb', Int.neg_mul, Int.mul_neg, hnn, hnat_mul,
          qOfInt_neg, qOfInt_neg, qOfInt_ofNat, qOfInt_ofNat, Q.neg_mul, Q.mul_neg, Q.neg_neg]

theorem qOfInt_nonneg_iff (z : Int) : (0 : Q) ≤ qOfInt z ↔ 0 ≤ z := by
  unfold qOfInt
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte, iff_true]; exact Q.ofNat_nonneg z.natAbs
  · simp only [hz, ↓reduceIte, iff_false]
    intro hle
    have hpos : (0 : Q) < Q.ofNat z.natAbs := Q.ofNat_pos (by omega)
    have hneg : -Q.ofNat z.natAbs < (0 : Q) := by
      have h1 := Q.add_lt_add_right hpos (-Q.ofNat z.natAbs)
      rw [Q.zero_add, Q.add_neg_cancel] at h1
      exact h1
    exact (Q.lt_iff_le_not_le.mp hneg).2 hle

theorem qOfInt_pos_iff (z : Int) : (0 : Q) < qOfInt z ↔ 0 < z := by
  rw [← Q.not_le]
  have h1 : (qOfInt z ≤ 0) ↔ (0 ≤ qOfInt (-z)) := by
    rw [qOfInt_neg]
    constructor
    · intro h; have := Q.neg_le_neg h; rwa [Q.neg_zero] at this
    · intro h; have := Q.neg_le_neg h; rwa [Q.neg_neg, Q.neg_zero] at this
  rw [h1, qOfInt_nonneg_iff]
  omega

theorem qOfInt_le_iff (a b : Int) : qOfInt a ≤ qOfInt b ↔ a ≤ b := by
  rw [← Q.sub_nonneg, ← qOfInt_sub, qOfInt_nonneg_iff]; omega

theorem qOfInt_lt_iff (a b : Int) : qOfInt a < qOfInt b ↔ a < b := by
  rw [← Q.sub_pos, ← qOfInt_sub, qOfInt_pos_iff]; omega

theorem q_le_of_mul_le_mul_left {c a b : Q} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have h1 := Q.mul_le_mul_of_nonneg_left h (Q.le_of_lt (Q.inv_pos hc))
  rw [← Q.mul_assoc, ← Q.mul_assoc, Q.inv_mul_cancel (Q.ne_of_lt hc).symm, Q.one_mul, Q.one_mul] at h1
  exact h1

theorem q_lt_of_mul_lt_mul_left {c a b : Q} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  have h1 := Q.mul_lt_mul_of_pos_left h (Q.inv_pos hc)
  rw [← Q.mul_assoc, ← Q.mul_assoc, Q.inv_mul_cancel (Q.ne_of_lt hc).symm, Q.one_mul, Q.one_mul] at h1
  exact h1

theorem q_le_iff_mul_le_mul_left {c a b : Q} (hc : 0 < c) : a ≤ b ↔ c * a ≤ c * b :=
  ⟨fun h => Q.mul_le_mul_of_nonneg_left h (Q.le_of_lt hc), q_le_of_mul_le_mul_left hc⟩

theorem q_lt_iff_mul_lt_mul_left {c a b : Q} (hc : 0 < c) : a < b ↔ c * a < c * b :=
  ⟨fun h => Q.mul_lt_mul_of_pos_left h hc, q_lt_of_mul_lt_mul_left hc⟩

/-! ## Section 2: Cleared-Denominator Integer Arithmetic Library for Replacement Section 5 -/

/-! ### 2.1 Core `2 * L`-Scaled Expressions (`B_v^LP`, `L_v(z)`, `M_0`, `M`, `M_new`) -/

/-- `2 * L * B_v^LP = 2L(L - k) - L * eta2 - 2L * bUsed - L * c` (where `eta2 = 2 * eta_v ∈ {0, 1}`). -/
def c5_twoL_B_LP (k L eta2 bUsed c : Nat) : Int :=
  2 * (L : Int) * ((L : Int) - (k : Int)) - (L : Int) * (eta2 : Int) -
  2 * (L : Int) * (bUsed : Int) - (L : Int) * (c : Int)

/-- `2 * L * L_v(z) = 4k * h + 2k * a + k * c` (equals `6k * a + 4k * (h - a) + k * c` when `a ≤ h`). -/
def c5_L2_scaled (k a h c : Nat) : Nat :=
  4 * k * h + 2 * k * a + k * c

/-- Exact `2 * L * M_0(v) = 2L * (B_v^LP - L_v(z))`. -/
def c5_twoL_M0 (k L eta2 bUsed c a h : Nat) : Int :=
  c5_twoL_B_LP k L eta2 bUsed c - (c5_L2_scaled k a h c : Int)

/-- Lower bound `(M0)` cleared by `2 * L` (using `a ≤ h` and `bUsed + b0 + c + h = L`). -/
def c5_twoL_M0_lb (k L eta2 bUsed b0 c : Nat) : Int :=
  2 * (L : Int) * ((L : Int) - 4 * (k : Int)) - (L : Int) * (eta2 : Int) -
  2 * ((L : Int) - 3 * (k : Int)) * (bUsed : Int) +
  (5 * (k : Int) - (L : Int)) * (c : Int) + 6 * (k : Int) * (b0 : Int)

/-- Exact `2 * L * M(v) = 2L * (M_0(v) - ((k / L) * Ctot - 1))` for Route 2. -/
def c5_twoL_M (k L eta2 bUsed c a h Ctot : Nat) : Int :=
  c5_twoL_M0 k L eta2 bUsed c a h - (2 * (k : Int) * (Ctot : Int) - 2 * (L : Int))

/-- `2 * L * max(0, (k / L) * Ctot - 1)`. -/
def c5_defStd_twoL (k L Ctot : Nat) : Int :=
  if k * Ctot ≤ L then 0 else 2 * (k : Int) * (Ctot : Int) - 2 * (L : Int)

/-- Exact `2 * L * M_new(v_1)` in Branch L State 3 (`R_card` remaining 3-edges and `d` dropped 3-edges). -/
def c5_twoL_Mnew (k L eta2 b1 c1 h1 d R_card Ctot : Nat) : Int :=
  c5_twoL_B_LP k L eta2 b1 c1 -
  (4 * (k : Int) * ((h1 : Int) - (d : Int)) + 2 * (k : Int) * (R_card : Int) + (k : Int) * (c1 : Int)) -
  (2 * (k : Int) * (2 * (d : Int) + (Ctot : Int)) - 2 * (L : Int))

/-- Display `(M0)` in `2 * L`-scaled integer form: exact slack is `2 * k * (h - a) ≥ 0`. -/
theorem c5_twoL_M0_ge_lb {k L eta2 bUsed b0 c a h : Nat}
    (hah : a ≤ h) (hdeg : bUsed + b0 + c + h = L) :
    c5_twoL_M0_lb k L eta2 bUsed b0 c ≤ c5_twoL_M0 k L eta2 bUsed c a h := by
  unfold c5_twoL_M0 c5_twoL_M0_lb c5_twoL_B_LP c5_L2_scaled
  have hdegZ : (h : Int) = (L : Int) - (bUsed : Int) - (b0 : Int) - (c : Int) := by omega
  have hcast : ((4 * k * h + 2 * k * a + k * c : Nat) : Int) =
      4 * (k : Int) * (h : Int) + 2 * (k : Int) * (a : Int) + (k : Int) * (c : Int) := by
    simp only [natCast_add_c5, natCast_mul_c5]; rfl
  rw [hcast]
  have hka : 2 * (k : Int) * (a : Int) ≤ 2 * (k : Int) * (h : Int) :=
    int_mul_le_mul_of_nonneg_left_c5 (by omega) (by omega)
  have hexp1 : 2 * (L : Int) * ((L : Int) - (k : Int)) =
      2 * ((L : Int) * (L : Int)) - 2 * ((k : Int) * (L : Int)) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc, Int.mul_comm (L : Int) (k : Int)]
  have hexp2 : 2 * (L : Int) * ((L : Int) - 4 * (k : Int)) =
      2 * ((L : Int) * (L : Int)) - 8 * ((k : Int) * (L : Int)) :=
    i_2L_sub_4k (k : Int) (L : Int)
  have hexp3 : 2 * ((L : Int) - 3 * (k : Int)) * (bUsed : Int) =
      2 * ((L : Int) * (bUsed : Int)) - 6 * ((k : Int) * (bUsed : Int)) := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc 2, i_mc_xy 2 3 6 (k : Int) (bUsed : Int) (by omega)]
  have hexp4 : (5 * (k : Int) - (L : Int)) * (c : Int) =
      5 * ((k : Int) * (c : Int)) - (L : Int) * (c : Int) := by
    rw [Int.sub_mul, Int.mul_assoc]
  have hexp5 : 6 * (k : Int) * (h : Int) =
      6 * ((k : Int) * (L : Int)) - 6 * ((k : Int) * (bUsed : Int)) -
      6 * ((k : Int) * (b0 : Int)) - 6 * ((k : Int) * (c : Int)) := by
    rw [hdegZ, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    simp only [Int.mul_assoc]
  have h42 : (4 : Int) + 2 = 6 := by omega
  have hexp6 : 6 * (k : Int) * (h : Int) = 4 * (k : Int) * (h : Int) + 2 * (k : Int) * (h : Int) := by
    rw [← Int.add_mul, ← Int.add_mul, h42]
  have hexp7 : 2 * (L : Int) * (bUsed : Int) = 2 * ((L : Int) * (bUsed : Int)) := Int.mul_assoc 2 _ _
  have hexp8 : 6 * (k : Int) * (b0 : Int) = 6 * ((k : Int) * (b0 : Int)) := Int.mul_assoc 6 _ _
  rw [hexp1, hexp2, hexp3, hexp4, hexp7, hexp8]
  omega

/-- Simplified `(M0)` lower bound dropping `(5k - L) * c ≥ 0` and `6k * b0 ≥ 0` and using `eta2 ≤ 1`. -/
theorem c5_twoL_M0_ge_simple {k L eta2 bUsed b0 c a h : Nat}
    (hp : LowerCaseParams k L) (heta : eta2 ≤ 1) (hah : a ≤ h) (hdeg : bUsed + b0 + c + h = L) :
    2 * (L : Int) * ((L : Int) - 4 * (k : Int)) - (L : Int) -
      2 * ((L : Int) - 3 * (k : Int)) * (bUsed : Int) ≤
    c5_twoL_M0 k L eta2 bUsed c a h := by
  have h1 := c5_twoL_M0_ge_lb (k := k) (eta2 := eta2) hah hdeg
  unfold c5_twoL_M0_lb at h1
  have h5c : 0 ≤ (5 * (k : Int) - (L : Int)) * (c : Int) :=
    int_mul_nonneg_c5 (by have := hp.hhigh; omega) (by omega)
  have h6b : 0 ≤ 6 * (k : Int) * (b0 : Int) :=
    int_mul_nonneg_c5 (by omega) (by omega)
  have hetaL : (L : Int) * (eta2 : Int) ≤ (L : Int) := by
    have := int_mul_le_mul_of_nonneg_left_c5 (by omega : (eta2 : Int) ≤ 1) (by omega : (0 : Int) ≤ (L : Int))
    rwa [Int.mul_one] at this
  omega

/-! ### 2.2 Step 5.1 Polynomial & Route 1 / Route 2 Inequalities -/

/-- Exact polynomial positivity for Route 1 uniqueness:
    `625 * (L² - 4kL - 3k² - 3L + 6k) = δ² + (148k - 75)δ + 1101k² - 5550k > 0`. -/
theorem c5_poly_route1_uniq {k L : Nat} (hp : LowerCaseParams k L) :
    0 < (L : Int) * (L : Int) - 4 * ((k : Int) * (L : Int)) - 3 * ((k : Int) * (k : Int)) -
      3 * (L : Int) + 6 * (k : Int) := by
  have ⟨δ, hδ0, hδ, hdd, hkd, hkk⟩ := int_delta_of_params hp
  have h1 : 625 * ((L : Int) * (L : Int)) = 15376 * ((k : Int) * (k : Int)) + 248 * ((k : Int) * δ) + δ * δ := by
    rw [scale625_LL, hδ, sq_124k_add_d]
  have h2 : 625 * (4 * ((k : Int) * (L : Int))) = 100 * (124 * ((k : Int) * (k : Int)) + (k : Int) * δ) := by
    have : 625 * (4 * ((k : Int) * (L : Int))) = 4 * (625 * ((k : Int) * (L : Int))) := by omega
    rw [this, scale625_kL, hδ, k_mul_124k_add_d]; omega
  have h3 : 625 * (3 * (L : Int)) = 75 * (124 * (k : Int) + δ) := by
    have : 625 * (3 * (L : Int)) = 75 * (25 * (L : Int)) := by omega
    rw [this, hδ]
  have hk26 : (26 : Int) ≤ (k : Int) := by have := hp.hk; omega
  omega

/-- Route 1 failing vertex lower bound on `b_1`: `L(2L - 8k - 1) < 2(L - 3k) b_1`. -/
theorem c5_route1_fail_b1_lb {k L eta2 b1 b0 c1 a1 h1 : Nat}
    (hp : LowerCaseParams k L) (heta : eta2 ≤ 1) (hah : a1 ≤ h1) (hdeg : b1 + b0 + c1 + h1 = L)
    (hfail : c5_twoL_M0 k L eta2 b1 c1 a1 h1 < 0) :
    2 * ((L : Int) * (L : Int)) - 8 * ((k : Int) * (L : Int)) - (L : Int) <
      2 * ((L : Int) - 3 * (k : Int)) * (b1 : Int) := by
  have hlb := c5_twoL_M0_ge_simple hp heta hah hdeg
  have hexp := i_2L_sub_4k (k : Int) (L : Int)
  omega

/-- Route 1 uniqueness: two distinct vertices with `b_1 + b_2 + (k - 2) ≤ L` cannot both fail `M_0 < 0`. -/
theorem c5_route1_pair_impossible {k L eta1 b1 b01 c1 a1 h1 eta2 b2 b02 c2 a2 h2 : Nat}
    (hp : LowerCaseParams k L)
    (he1 : eta1 ≤ 1) (ha1 : a1 ≤ h1) (hd1 : b1 + b01 + c1 + h1 = L)
    (he2 : eta2 ≤ 1) (ha2 : a2 ≤ h2) (hd2 : b2 + b02 + c2 + h2 = L)
    (hbal : b1 + b2 + (k - 2) ≤ L)
    (hf1 : c5_twoL_M0 k L eta1 b1 c1 a1 h1 < 0)
    (hf2 : c5_twoL_M0 k L eta2 b2 c2 a2 h2 < 0) : False := by
  have hb1 := c5_route1_fail_b1_lb hp he1 ha1 hd1 hf1
  have hb2 := c5_route1_fail_b1_lb hp he2 ha2 hd2 hf2
  have hsum : 2 * (2 * ((L : Int) * (L : Int)) - 8 * ((k : Int) * (L : Int)) - (L : Int)) <
      2 * ((L : Int) - 3 * (k : Int)) * ((b1 : Int) + (b2 : Int)) := by
    rw [Int.mul_add]; omega
  have hbalZ : (b1 : Int) + (b2 : Int) ≤ (L : Int) - (k : Int) + 2 := by
    have := hp.hk; omega
  have hle : 2 * ((L : Int) - 3 * (k : Int)) * ((b1 : Int) + (b2 : Int)) ≤
      2 * ((L : Int) - 3 * (k : Int)) * ((L : Int) - (k : Int) + 2) :=
    int_mul_le_mul_of_nonneg_left_c5 hbalZ (by have := hp.three_k_lt_L; omega)
  have hexp : ((L : Int) - 3 * (k : Int)) * ((L : Int) - (k : Int) + 2) =
      (L : Int) * (L : Int) - 4 * ((k : Int) * (L : Int)) + 3 * ((k : Int) * (k : Int)) +
      2 * (L : Int) - 6 * (k : Int) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub,
        Int.mul_comm (L : Int) (k : Int), Int.mul_assoc 3 (k : Int) (L : Int),
        Int.mul_assoc 3 (k : Int) (k : Int)]
    omega
  have h2assoc : 2 * ((L : Int) - 3 * (k : Int)) * ((L : Int) - (k : Int) + 2) =
      2 * (((L : Int) - 3 * (k : Int)) * ((L : Int) - (k : Int) + 2)) := Int.mul_assoc 2 _ _
  have hpoly := c5_poly_route1_uniq hp
  omega

/-- Route 1 forces `α̃ = (2 b_1 + c_1) / L > 21/25 = 0.84` (already `25 * (2 * b_1) > 21 * L`). -/
theorem c5_route1_alpha_ge_84 {k L eta2 b1 b0 c1 a1 h1 : Nat}
    (hp : LowerCaseParams k L) (heta : eta2 ≤ 1) (hah : a1 ≤ h1) (hdeg : b1 + b0 + c1 + h1 = L)
    (hfail : c5_twoL_M0 k L eta2 b1 c1 a1 h1 < 0) :
    21 * L ≤ 25 * (2 * b1 + c1) := by
  have hb1 := c5_route1_fail_b1_lb hp heta hah hdeg hfail
  have hlin : 137 * (k : Int) + 25 ≤ 29 * (L : Int) := by
    have := hp.hk; have := hp.hlow; omega
  have hmul : 21 * ((L : Int) - 3 * (k : Int)) * (L : Int) ≤
      25 * (2 * ((L : Int) * (L : Int)) - 8 * ((k : Int) * (L : Int)) - (L : Int)) := by
    have h1 : 0 ≤ (29 * (L : Int) - 137 * (k : Int) - 25) * (L : Int) :=
      int_mul_nonneg_c5 (by omega) (by omega)
    have h2 : (29 * (L : Int) - 137 * (k : Int) - 25) * (L : Int) =
        29 * ((L : Int) * (L : Int)) - 137 * ((k : Int) * (L : Int)) - 25 * (L : Int) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    have h3 : 21 * ((L : Int) - 3 * (k : Int)) * (L : Int) =
        21 * ((L : Int) * (L : Int)) - 63 * ((k : Int) * (L : Int)) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc 21, i_mc_xy 21 3 63 (k : Int) (L : Int) (by omega)]
    omega
  have hlt : ((L : Int) - 3 * (k : Int)) * (21 * (L : Int)) <
      ((L : Int) - 3 * (k : Int)) * (50 * (b1 : Int)) := by
    have hL1 : ((L : Int) - 3 * (k : Int)) * (21 * (L : Int)) =
        21 * ((L : Int) - 3 * (k : Int)) * (L : Int) := by
      rw [i_m1r 21, ← Int.mul_assoc 21]
    have hR1 : ((L : Int) - 3 * (k : Int)) * (50 * (b1 : Int)) =
        25 * (2 * ((L : Int) - 3 * (k : Int)) * (b1 : Int)) := by
      rw [i_m1r 50, ← i_mc 25 2 50 _ (by omega), ← Int.mul_assoc 2]
    omega
  have hpos : (0 : Int) < (L : Int) - 3 * (k : Int) := by have := hp.three_k_lt_L; omega
  have h50 : 21 * (L : Int) < 50 * (b1 : Int) := by
    by_cases hge : 50 * (b1 : Int) ≤ 21 * (L : Int)
    · have := int_mul_le_mul_of_nonneg_left_c5 hge (by omega : (0 : Int) ≤ (L : Int) - 3 * (k : Int))
      omega
    · omega
  omega

/-- Exact polynomial positivity for Route 2 pair sum:
    `625 * (2L² - 10kL + 2k² + L - 4k) = 2δ² + (246k + 25)δ + 1002k² + 600k > 0`. -/
theorem c5_poly_route2_uniq {k L : Nat} (hp : LowerCaseParams k L) :
    0 < 2 * ((L : Int) * (L : Int)) - 10 * ((k : Int) * (L : Int)) + 2 * ((k : Int) * (k : Int)) +
      (L : Int) - 4 * (k : Int) := by
  have ⟨δ, hδ0, hδ, hdd, hkd, hkk⟩ := int_delta_of_params hp
  have h1 : 625 * (2 * ((L : Int) * (L : Int))) =
      2 * (15376 * ((k : Int) * (k : Int)) + 248 * ((k : Int) * δ) + δ * δ) := by
    have : 625 * (2 * ((L : Int) * (L : Int))) = 2 * (625 * ((L : Int) * (L : Int))) := by omega
    rw [this, scale625_LL, hδ, sq_124k_add_d]
  have h2 : 625 * (10 * ((k : Int) * (L : Int))) =
      250 * (124 * ((k : Int) * (k : Int)) + (k : Int) * δ) := by
    have : 625 * (10 * ((k : Int) * (L : Int))) = 10 * (625 * ((k : Int) * (L : Int))) := by omega
    rw [this, scale625_kL, hδ, k_mul_124k_add_d]; omega
  have h3 : 625 * (L : Int) = 25 * (124 * (k : Int) + δ) := by
    have : 625 * (L : Int) = 25 * (25 * (L : Int)) := by omega
    rw [this, hδ]
  have hk26 : (26 : Int) ≤ (k : Int) := by have := hp.hk; omega
  omega

/-- Route 2 pair sum positivity: `0 < M(v_1) + M(v_2)` (giving uniqueness of `v_1` and `(W-ok)`). -/
theorem c5_route2_pair_sum_pos {k L Ctot eta1 b1 b01 c1 a1 h1 eta2 b2 b02 c2 a2 h2 : Nat}
    (hp : LowerCaseParams k L)
    (he1 : eta1 ≤ 1) (ha1 : a1 ≤ h1) (hd1 : b1 + b01 + c1 + h1 = L)
    (he2 : eta2 ≤ 1) (ha2 : a2 ≤ h2) (hd2 : b2 + b02 + c2 + h2 = L)
    (hbal : b1 + b2 + Ctot + (k - 2) ≤ L) :
    0 < c5_twoL_M k L eta1 b1 c1 a1 h1 Ctot + c5_twoL_M k L eta2 b2 c2 a2 h2 Ctot := by
  have hm1 := c5_twoL_M0_ge_simple hp he1 ha1 hd1
  have hm2 := c5_twoL_M0_ge_simple hp he2 ha2 hd2
  unfold c5_twoL_M
  have hexp := i_2L_sub_4k (k : Int) (L : Int)
  have h1 : 2 * ((L : Int) - 3 * (k : Int)) * (b1 : Int) + 2 * ((L : Int) - 3 * (k : Int)) * (b2 : Int) ≤
      4 * (k : Int) * ((b1 : Int) + (b2 : Int)) := by
    rw [← Int.mul_add]
    exact int_mul_le_mul_of_nonneg_right_c5 (by have := hp.hhigh; omega) (by omega)
  have hbalZ : (b1 : Int) + (b2 : Int) + (Ctot : Int) ≤ (L : Int) - (k : Int) + 2 := by
    have := hp.hk; omega
  have h2 : 4 * (k : Int) * ((b1 : Int) + (b2 : Int)) + 4 * ((k : Int) * (Ctot : Int)) ≤
      4 * ((k : Int) * (L : Int)) - 4 * ((k : Int) * (k : Int)) + 8 * (k : Int) := by
    have hmul := int_mul_le_mul_of_nonneg_left_c5 hbalZ (by omega : (0 : Int) ≤ 4 * (k : Int))
    have hL : 4 * (k : Int) * ((b1 : Int) + (b2 : Int) + (Ctot : Int)) =
        4 * (k : Int) * ((b1 : Int) + (b2 : Int)) + 4 * ((k : Int) * (Ctot : Int)) := by
      rw [Int.mul_add, Int.mul_assoc 4 (k : Int) (Ctot : Int)]
    have hR : 4 * (k : Int) * ((L : Int) - (k : Int) + 2) =
        4 * ((k : Int) * (L : Int)) - 4 * ((k : Int) * (k : Int)) + 8 * (k : Int) := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_assoc 4 (k : Int) (L : Int),
          Int.mul_assoc 4 (k : Int) (k : Int)]
      omega
    omega
  have hpoly := c5_poly_route2_uniq hp
  have hkc : 2 * (k : Int) * (Ctot : Int) = 2 * ((k : Int) * (Ctot : Int)) := Int.mul_assoc _ _ _
  omega

/-- Route 2 `(M-low)` in `(b_1, c_1)` form (cleared by `2 * L`). -/
theorem c5_route2_M_low_b1_c1 {k L Ctot eta2 b1 b0 c1 a1 h1 : Nat}
    (hp : LowerCaseParams k L) (heta : eta2 ≤ 1) (hah : a1 ≤ h1) (hdeg : b1 + b0 + c1 + h1 = L)
    (hbal : b1 + Ctot + (k - 2) ≤ L)
    (hfail : c5_twoL_M k L eta2 b1 c1 a1 h1 Ctot < 0) :
    2 * ((L : Int) * (L : Int) - 5 * ((k : Int) * (L : Int)) + (k : Int) * (k : Int)) -
      2 * ((L : Int) - 4 * (k : Int)) * (b1 : Int) + (5 * (k : Int) - (L : Int)) * (c1 : Int) < 0 := by
  have hlb := c5_twoL_M0_ge_lb (k := k) (eta2 := eta2) hah hdeg
  unfold c5_twoL_M at hfail
  unfold c5_twoL_M0_lb at hlb
  have h6b : 0 ≤ 6 * (k : Int) * (b0 : Int) := int_mul_nonneg_c5 (by omega) (by omega)
  have hetaL : (L : Int) * (eta2 : Int) ≤ (L : Int) := by
    have := int_mul_le_mul_of_nonneg_left_c5 (by omega : (eta2 : Int) ≤ 1) (by omega : (0 : Int) ≤ (L : Int))
    rwa [Int.mul_one] at this
  have hC : 2 * (k : Int) * (Ctot : Int) ≤
      2 * ((k : Int) * (L : Int)) - 2 * ((k : Int) * (k : Int)) + 4 * (k : Int) - 2 * ((k : Int) * (b1 : Int)) := by
    have hbalZ : (Ctot : Int) ≤ (L : Int) - (k : Int) + 2 - (b1 : Int) := by
      have := hp.hk; omega
    have hmul := int_mul_le_mul_of_nonneg_left_c5 hbalZ (by omega : (0 : Int) ≤ 2 * (k : Int))
    have hR : 2 * (k : Int) * ((L : Int) - (k : Int) + 2 - (b1 : Int)) =
        2 * ((k : Int) * (L : Int)) - 2 * ((k : Int) * (k : Int)) + 4 * (k : Int) - 2 * ((k : Int) * (b1 : Int)) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_sub,
          Int.mul_assoc 2 (k : Int) (L : Int), Int.mul_assoc 2 (k : Int) (k : Int),
          Int.mul_assoc 2 (k : Int) (b1 : Int)]
      omega
    omega
  have hexp1 := i_2L_sub_4k (k : Int) (L : Int)
  have hexp2 : 2 * ((L : Int) - 3 * (k : Int)) * (b1 : Int) =
      2 * ((L : Int) - 4 * (k : Int)) * (b1 : Int) + 2 * ((k : Int) * (b1 : Int)) := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.sub_mul,
        i_mc_xy 2 3 6 (k : Int) (b1 : Int) (by omega),
        i_mc_xy 2 4 8 (k : Int) (b1 : Int) (by omega)]
    omega
  have hL4k : 4 * (k : Int) < (L : Int) := by have := hp.four_k_lt_L; omega
  omega

/-- Route 2 `(M-low)` in `(2 b_1 + c_1, c_1)` form (cleared by `2 * L`). -/
theorem c5_route2_M_low {k L Ctot eta2 b1 b0 c1 a1 h1 : Nat}
    (hp : LowerCaseParams k L) (heta : eta2 ≤ 1) (hah : a1 ≤ h1) (hdeg : b1 + b0 + c1 + h1 = L)
    (hbal : b1 + Ctot + (k - 2) ≤ L)
    (hfail : c5_twoL_M k L eta2 b1 c1 a1 h1 Ctot < 0) :
    2 * ((L : Int) * (L : Int) - 5 * ((k : Int) * (L : Int)) + (k : Int) * (k : Int)) -
      ((L : Int) - 4 * (k : Int)) * (2 * (b1 : Int) + (c1 : Int)) + (k : Int) * (c1 : Int) < 0 := by
  have h1 := c5_route2_M_low_b1_c1 hp heta hah hdeg hbal hfail
  have hid : ((L : Int) - 4 * (k : Int)) * (2 * (b1 : Int) + (c1 : Int)) - (k : Int) * (c1 : Int) =
      2 * ((L : Int) - 4 * (k : Int)) * (b1 : Int) - (5 * (k : Int) - (L : Int)) * (c1 : Int) := by
    rw [Int.mul_add, i_m1r 2 ((L : Int) - 4 * (k : Int)) (b1 : Int), ← Int.mul_assoc 2,
        Int.sub_mul, Int.sub_mul, Int.mul_assoc 4 (k : Int) (c1 : Int),
        Int.mul_assoc 5 (k : Int) (c1 : Int)]
    omega
  omega

/-- Route 2 `(M-low)` upper bound on `25 * k * c_1` when `25 * (2 b_1 + c_1) < 21 * L` (Branch L). -/
theorem c5_route2_M_low_c1_ub {k L Ctot eta2 b1 b0 c1 a1 h1 : Nat}
    (hp : LowerCaseParams k L) (heta : eta2 ≤ 1) (hah : a1 ≤ h1) (hdeg : b1 + b0 + c1 + h1 = L)
    (hbal : b1 + Ctot + (k - 2) ≤ L)
    (hfail : c5_twoL_M k L eta2 b1 c1 a1 h1 Ctot < 0)
    (halpha : 25 * (2 * b1 + c1) < 21 * L) :
    25 * ((k : Int) * (c1 : Int)) <
      -29 * ((L : Int) * (L : Int)) + 166 * ((k : Int) * (L : Int)) - 50 * ((k : Int) * (k : Int)) := by
  have hm := c5_route2_M_low hp heta hah hdeg hbal hfail
  have hmul : ((L : Int) - 4 * (k : Int)) * (25 * (2 * (b1 : Int) + (c1 : Int))) <
      ((L : Int) - 4 * (k : Int)) * (21 * (L : Int)) :=
    int_mul_lt_mul_of_pos_left_c5 (by omega) (by have := hp.four_k_lt_L; omega)
  have hL1 : 25 * (((L : Int) - 4 * (k : Int)) * (2 * (b1 : Int) + (c1 : Int))) =
      ((L : Int) - 4 * (k : Int)) * (25 * (2 * (b1 : Int) + (c1 : Int))) :=
    (i_m1r 25 _ _).symm
  have hR1 : ((L : Int) - 4 * (k : Int)) * (21 * (L : Int)) =
      21 * ((L : Int) * (L : Int)) - 84 * ((k : Int) * (L : Int)) := by
    rw [Int.sub_mul, i_m1r 21 (L : Int) (L : Int), i_m2 4 21 84 (k : Int) (L : Int) (by omega)]
  omega

/-! ### 2.3 Step 5.2 (Branch H: `21 * L ≤ 25 * (2 b_1 + c_1)`) Full-Rank, Deficit & Margin Inequalities -/

/-- Branch H vertex `v_1` parity bound from `(TC)` and odd `L`. -/
theorem c5_branchH_v1_half_bound {L b1 c1 : Nat}
    (hodd : L % 2 = 1) (hTC : 2 * b1 + c1 ≤ L - 1) :
    b1 + (c1 + 1) / 2 ≤ (L - 1) / 2 := by
  omega

/-- Branch H vertex `v_1` auto-pass: no LP constraint needed at `v_1`! -/
theorem c5_branchH_v1_autopass {k L b1 c1 kH u1 : Nat}
    (hodd : L % 2 = 1) (hL : 4 * k - 5 ≤ L) (hTC : 2 * b1 + c1 ≤ L - 1)
    (hku : kH + u1 = k) (hu1 : u1 ≤ c1) :
    b1 + kH + u1 + (c1 - u1 + 1) / 2 ≤ L - (k - 2) := by
  omega

/-- Branch H full rank, Case A (`q = 2, J = ∅`). -/
theorem c5_branchH_rank_caseA_q2_Jempty {k L b1 c1 : Nat}
    (hp : LowerCaseParams k L) (halpha : 21 * L ≤ 25 * (2 * b1 + c1)) :
    2 * k ≤ 2 * b1 + c1 := by
  have := hp.hlow; omega

/-- Branch H full rank, Case A (`q = 2, |J| ≥ 1`). -/
theorem c5_branchH_rank_caseA_q2_Jne {k L b1 c1 C'tot : Nat}
    (hp : LowerCaseParams k L) (halpha : 21 * L ≤ 25 * (2 * b1 + c1))
    (hbal : b1 + c1 + C'tot + (k - 2) ≤ L) :
    2 * (k - 1) + C'tot ≤ 2 * b1 + c1 := by
  have := hp.hk; have := hp.hlow; omega

/-- Branch H full rank, Case A (`q ≥ 3, J = ∅`). -/
theorem c5_branchH_rank_caseA_q3_Jempty {k L b1 c1 q : Nat}
    (hp : LowerCaseParams k L) (halpha : 21 * L ≤ 25 * (2 * b1 + c1)) (hq : 3 ≤ q) :
    3 * k * (q - 1) ≤ (q - 2) * L + (2 * b1 + c1) := by
  have hL3k : 3 * k ≤ L := by have := hp.three_k_lt_L; omega
  have ha3k : 3 * k ≤ 2 * b1 + c1 := by have := hp.hlow; omega
  have hmul : (q - 2) * (3 * k) ≤ (q - 2) * L := Nat.mul_le_mul_left (q - 2) hL3k
  have hid : 3 * k * (q - 1) = (q - 2) * (3 * k) + 3 * k := by
    have hq1 : q - 1 = (q - 2) + 1 := by omega
    rw [hq1, Nat.mul_add, Nat.mul_one, Nat.mul_comm (3 * k) (q - 2)]
  omega

/-- Branch H full rank, Case A (`q ≥ 3, |J| ≥ 1`). -/
theorem c5_branchH_rank_caseA_q3_Jne {k L b1 c1 C'tot q Jcard : Nat}
    (hp : LowerCaseParams k L) (halpha : 21 * L ≤ 25 * (2 * b1 + c1))
    (hbal : b1 + c1 + C'tot + (k - 2) ≤ L) (hq : 3 ≤ q) :
    3 * k * (q - 1) + C'tot ≤ (q - 2) * L + (2 * b1 + c1) + 3 * Jcard := by
  have hL3k : 3 * k ≤ L := by have := hp.three_k_lt_L; omega
  have hbase : 6 * k + C'tot ≤ L + (2 * b1 + c1) := by
    have := hp.hk; have := hp.hlow; omega
  have hmul : (q - 3) * (3 * k) ≤ (q - 3) * L := Nat.mul_le_mul_left (q - 3) hL3k
  have hid1 : (q - 2) * L = (q - 3) * L + L := by
    have hq2 : q - 2 = (q - 3) + 1 := by omega
    rw [hq2, Nat.add_mul, Nat.one_mul]
  have hid2 : 3 * k * (q - 1) = (q - 3) * (3 * k) + 6 * k := by
    have hq1 : q - 1 = (q - 3) + 2 := by omega
    rw [hq1, Nat.mul_add, Nat.mul_comm (3 * k) (q - 3)]; omega
  omega

/-- Branch H full rank, Case B1 (`m_0 ≥ 1, q = 1`): unconditional parity argument! -/
theorem c5_branchH_rank_caseB1_parity {k b1 b0 hv1 s0 : Nat}
    (h1 : 1 + b1 + b0 ≤ hv1) (h2 : (k - 2) + s0 ≤ hv1 + b0 + b1) (hs0 : s0 ≤ k) :
    s0 ≤ hv1 := by
  omega

/-- Branch H deficit, Case B1 (`m_0 = k, q = 1`): `L * k < 2 * k * hv1 + k * c1`. -/
theorem c5_branchH_def_caseB1_full {k L hv1 c1 : Nat}
    (hk : 0 < k) (h2h : L + 1 ≤ 2 * hv1 + c1) :
    L * k < 2 * k * hv1 + k * c1 := by
  have hmul : (L + 1) * k ≤ (2 * hv1 + c1) * k := Nat.mul_le_mul_right k h2h
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm (2 * hv1) k,
      ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_comm c1 k] at hmul
  omega

/-- Branch H deficit, Case B1 (`1 ≤ m_0 ≤ k - 1, q = 1`): `L * m0 - 2 * k * hv1 < k * c1 - L`. -/
theorem c5_branchH_def_caseB1_partial {k L hv1 c1 m0 : Nat}
    (hk : 0 < k) (hm0 : m0 + 1 ≤ k) (h2h : L + 1 ≤ 2 * hv1 + c1) :
    (L : Int) * (m0 : Int) - 2 * (k : Int) * (hv1 : Int) < (k : Int) * (c1 : Int) - (L : Int) := by
  have h1 := c5_branchH_def_caseB1_full hk h2h
  have hm : (m0 + 1) * L ≤ k * L := Nat.mul_le_mul_right L hm0
  have hmul1 : ((L * k : Nat) : Int) = (k : Int) * (L : Int) := by rw [natCast_mul_c5, Int.mul_comm]
  have hmul2 : ((2 * k * hv1 : Nat) : Int) = 2 * (k : Int) * (hv1 : Int) := by
    simp only [natCast_mul_c5]; rfl
  have hmul3 : ((k * c1 : Nat) : Int) = (k : Int) * (c1 : Int) := natCast_mul_c5 k c1
  have hmul4 : (((m0 + 1) * L : Nat) : Int) = (L : Int) * (m0 : Int) + (L : Int) := by
    rw [Nat.add_mul, Nat.one_mul, natCast_add_c5, natCast_mul_c5, Int.mul_comm]
  have hmul5 : ((k * L : Nat) : Int) = (k : Int) * (L : Int) := natCast_mul_c5 k L
  omega

/-- Branch H full rank, Case B2 (`m_0 ≥ 1, q ≥ 2`): unconditional for all `L > 4k + 2`! -/
theorem c5_branchH_rank_caseB2 {k L q m0 Jcard : Nat}
    (hp : LowerCaseParams k L) (hq : 2 ≤ q) (hm0 : m0 ≤ k) :
    3 * m0 + 3 * k * (q - 1) + 2 ≤ (q - 1) * L + k + m0 + 2 * Jcard := by
  have hL4 : 4 * k + 2 < L := by have := hp.four_k_add24_lt_L; omega
  have hmul : (q - 1) * (4 * k + 2) ≤ (q - 1) * L := Nat.mul_le_mul_left (q - 1) (by omega)
  have hstep : (q - 1) * (4 * k + 2) = (q - 1) * (3 * k) + (q - 1) * (k + 2) := by
    have : 4 * k + 2 = 3 * k + (k + 2) := by omega
    rw [this, Nat.mul_add]
  have hge1 : k + 2 ≤ (q - 1) * (k + 2) := by
    have := Nat.mul_le_mul_right (k + 2) (by omega : 1 ≤ q - 1)
    rwa [Nat.one_mul] at this
  have hcomm : (q - 1) * (3 * k) = 3 * k * (q - 1) := Nat.mul_comm _ _
  omega

/-- Exact polynomial positivity for Branch H margin `G_0`:
    `625 * (21L² - 71kL - 125L - 150k² + 300k) = 21δ² + (3433k - 3125)δ + k(9046k - 200000) > 0`
    for all `k ≥ 26` (`9046 * 26 - 200000 = +35196 > 0`, exact rational `8799/38750`). -/
theorem c5_poly_branchH_G0 {k L : Nat} (hp : LowerCaseParams k L) :
    0 < 21 * ((L : Int) * (L : Int)) - 71 * ((k : Int) * (L : Int)) - 125 * (L : Int) -
      150 * ((k : Int) * (k : Int)) + 300 * (k : Int) := by
  have ⟨δ, hδ0, hδ, hdd, hkd, hkk⟩ := int_delta_of_params hp
  have h1 : 625 * (21 * ((L : Int) * (L : Int))) =
      21 * (15376 * ((k : Int) * (k : Int)) + 248 * ((k : Int) * δ) + δ * δ) := by
    have : 625 * (21 * ((L : Int) * (L : Int))) = 21 * (625 * ((L : Int) * (L : Int))) := by omega
    rw [this, scale625_LL, hδ, sq_124k_add_d]
  have h2 : 625 * (71 * ((k : Int) * (L : Int))) =
      1775 * (124 * ((k : Int) * (k : Int)) + (k : Int) * δ) := by
    have : 625 * (71 * ((k : Int) * (L : Int))) = 71 * (625 * ((k : Int) * (L : Int))) := by omega
    rw [this, scale625_kL, hδ, k_mul_124k_add_d]; omega
  have h3 : 625 * (125 * (L : Int)) = 3125 * (124 * (k : Int) + δ) := by
    have : 625 * (125 * (L : Int)) = 3125 * (25 * (L : Int)) := by omega
    rw [this, hδ]
  have hk26 : (26 : Int) ≤ (k : Int) := by have := hp.hk; omega
  omega

/-- Helper: unified `2 * L`-scaled `G_0` lower bound for Branch H margins (Deficits 2 and 3). -/
private theorem c5_branchH_G0_gap {k L etaw bw b0w cw aw hw b1 c1 C'tot : Nat}
    (hp : LowerCaseParams k L) (hetaw : etaw ≤ 1) (haw : aw ≤ hw) (hdw : bw + b0w + cw + hw = L)
    (hbal : bw + b1 + c1 + C'tot + (k - 2) ≤ L)
    (halpha : 21 * L ≤ 25 * (2 * b1 + c1)) :
    2 * ((L : Int) - 3 * (k : Int)) * (C'tot : Int) <
      c5_twoL_M0 k L etaw bw cw aw hw -
        (2 * (k : Int) * (L : Int) - 2 * (k : Int) * (2 * (b1 : Int) + (c1 : Int))) := by
  have hm := c5_twoL_M0_ge_simple hp hetaw haw hdw
  have hbw_ub : 2 * (bw : Int) ≤
      2 * ((L : Int) - (k : Int) + 2) - (2 * (b1 : Int) + (c1 : Int)) - 2 * (C'tot : Int) := by
    have := hp.hk; omega
  have hmul_bw : ((L : Int) - 3 * (k : Int)) * (2 * (bw : Int)) ≤
      ((L : Int) - 3 * (k : Int)) *
        (2 * ((L : Int) - (k : Int) + 2) - (2 * (b1 : Int) + (c1 : Int)) - 2 * (C'tot : Int)) :=
    int_mul_le_mul_of_nonneg_left_c5 hbw_ub (by have := hp.three_k_lt_L; omega)
  have hbw_comm : 2 * ((L : Int) - 3 * (k : Int)) * (bw : Int) =
      ((L : Int) - 3 * (k : Int)) * (2 * (bw : Int)) := by
    rw [Int.mul_assoc 2, ← i_m1r 2]
  have hexp1 := i_2L_sub_4k (k : Int) (L : Int)
  have hexp2 : ((L : Int) - 3 * (k : Int)) *
        (2 * ((L : Int) - (k : Int) + 2) - (2 * (b1 : Int) + (c1 : Int)) - 2 * (C'tot : Int)) =
      2 * ((L : Int) * (L : Int)) - 8 * ((k : Int) * (L : Int)) + 6 * ((k : Int) * (k : Int)) +
      4 * (L : Int) - 12 * (k : Int) -
      ((L : Int) - 3 * (k : Int)) * (2 * (b1 : Int) + (c1 : Int)) -
      2 * ((L : Int) - 3 * (k : Int)) * (C'tot : Int) := by
    rw [Int.mul_sub, Int.mul_sub]
    have ha : ((L : Int) - 3 * (k : Int)) * (2 * ((L : Int) - (k : Int) + 2)) =
        2 * ((L : Int) * (L : Int)) - 8 * ((k : Int) * (L : Int)) + 6 * ((k : Int) * (k : Int)) +
        4 * (L : Int) - 12 * (k : Int) := by
      rw [i_m1r 2]
      simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
      rw [Int.mul_comm (L : Int) (k : Int), Int.mul_assoc 3 (k : Int) (L : Int),
          Int.mul_assoc 3 (k : Int) (k : Int)]
      omega
    have hb : ((L : Int) - 3 * (k : Int)) * (2 * (C'tot : Int)) =
        2 * ((L : Int) - 3 * (k : Int)) * (C'tot : Int) := by
      rw [i_m1r 2, ← Int.mul_assoc 2]
    rw [ha, hb]
  have hexp3 : ((L : Int) - (k : Int)) * (2 * (b1 : Int) + (c1 : Int)) =
      2 * (k : Int) * (2 * (b1 : Int) + (c1 : Int)) +
      ((L : Int) - 3 * (k : Int)) * (2 * (b1 : Int) + (c1 : Int)) := by
    rw [← Int.add_mul]; congr 1; omega
  have hmul_alpha : ((L : Int) - (k : Int)) * (21 * (L : Int)) ≤
      ((L : Int) - (k : Int)) * (25 * (2 * (b1 : Int) + (c1 : Int))) :=
    int_mul_le_mul_of_nonneg_left_c5 (by omega) (by have := hp.four_k_lt_L; omega)
  have hA1 : 25 * (((L : Int) - (k : Int)) * (2 * (b1 : Int) + (c1 : Int))) =
      ((L : Int) - (k : Int)) * (25 * (2 * (b1 : Int) + (c1 : Int))) :=
    (i_m1r 25 _ _).symm
  have hA2 : ((L : Int) - (k : Int)) * (21 * (L : Int)) =
      21 * ((L : Int) * (L : Int)) - 21 * ((k : Int) * (L : Int)) := by
    rw [Int.sub_mul, i_m1r 21 (L : Int) (L : Int), i_m1r 21 (k : Int) (L : Int)]
  have hG0 := c5_poly_branchH_G0 hp
  have h2kL : 2 * (k : Int) * (L : Int) = 2 * ((k : Int) * (L : Int)) := Int.mul_assoc _ _ _
  omega

/-- Branch H margin against Deficit 2: `0 < M_0(w) - (1 - α̃) k` (cleared by `2 * L`). -/
theorem c5_branchH_margin_def2 {k L etaw bw b0w cw aw hw b1 c1 C'tot : Nat}
    (hp : LowerCaseParams k L) (hetaw : etaw ≤ 1) (haw : aw ≤ hw) (hdw : bw + b0w + cw + hw = L)
    (hbal : bw + b1 + c1 + C'tot + (k - 2) ≤ L)
    (halpha : 21 * L ≤ 25 * (2 * b1 + c1)) :
    0 < c5_twoL_M0 k L etaw bw cw aw hw -
      (2 * (k : Int) * (L : Int) - 2 * (k : Int) * (2 * (b1 : Int) + (c1 : Int))) := by
  have hgap := c5_branchH_G0_gap hp hetaw haw hdw hbal halpha
  have hnn : 0 ≤ 2 * ((L : Int) - 3 * (k : Int)) * (C'tot : Int) :=
    int_mul_nonneg_c5 (by have := hp.three_k_lt_L; omega) (by omega)
  omega

/-- Branch H margin against Deficit 3: `0 < M_0(w) - ((1 - α̃) k + (k / L) C'_tot - 1)` (cleared by `2 * L`). -/
theorem c5_branchH_margin_def3 {k L etaw bw b0w cw aw hw b1 c1 C'tot : Nat}
    (hp : LowerCaseParams k L) (hetaw : etaw ≤ 1) (haw : aw ≤ hw) (hdw : bw + b0w + cw + hw = L)
    (hbal : bw + b1 + c1 + C'tot + (k - 2) ≤ L)
    (halpha : 21 * L ≤ 25 * (2 * b1 + c1)) :
    0 < c5_twoL_M0 k L etaw bw cw aw hw -
      (2 * (k : Int) * (L : Int) - 2 * (k : Int) * (2 * (b1 : Int) + (c1 : Int)) +
       2 * (k : Int) * (C'tot : Int) - 2 * (L : Int)) := by
  have hgap := c5_branchH_G0_gap hp hetaw haw hdw hbal halpha
  have hdiff : 2 * ((L : Int) - 3 * (k : Int)) * (C'tot : Int) - 2 * (k : Int) * (C'tot : Int) =
      2 * ((L : Int) - 4 * (k : Int)) * (C'tot : Int) := by
    rw [← Int.sub_mul]; congr 1; omega
  have hnn : 0 ≤ 2 * ((L : Int) - 4 * (k : Int)) * (C'tot : Int) :=
    int_mul_nonneg_c5 (by have := hp.four_k_lt_L; omega) (by omega)
  have hLpos : (0 : Int) < (L : Int) := by have := hp.L_pos; omega
  omega

/-! ### 2.4 Step 5.3 (Branch L: `25 * (2 b_1 + c_1) < 21 * L`, Route 2) Margin Inequalities -/

/-- Exact integer ceiling `d_ceil = ⌈(L / k)(-M(v_1))⌉ = ⌈(-2L * M(v_1)) / (2k)⌉` for Branch L. -/
def c5_branchL_dCeil (k : Nat) (twoL_M : Int) : Nat :=
  ((-twoL_M).natAbs + 2 * k - 1) / (2 * k)

theorem c5_branchL_dCeil_pos {k : Nat} {twoL_M : Int} (hk : 0 < k) (hneg : twoL_M < 0) :
    1 ≤ c5_branchL_dCeil k twoL_M := by
  unfold c5_branchL_dCeil
  have h1 : 1 ≤ (-twoL_M).natAbs := by omega
  have h2 : 2 * k ≤ (-twoL_M).natAbs + 2 * k - 1 := by omega
  have hdiv := Nat.div_le_div_right (c := 2 * k) h2
  rw [Nat.div_self (by omega)] at hdiv
  exact hdiv

theorem c5_branchL_dCeil_lb {k : Nat} {twoL_M : Int} (hk : 0 < k) (hneg : twoL_M < 0) :
    -twoL_M ≤ 2 * (k : Int) * (c5_branchL_dCeil k twoL_M : Int) := by
  unfold c5_branchL_dCeil
  let m := (-twoL_M).natAbs
  change -twoL_M ≤ 2 * (k : Int) * (((m + 2 * k - 1) / (2 * k) : Nat) : Int)
  have hm : (m : Int) = -twoL_M := by dsimp only [m]; omega
  have h2k : 0 < 2 * k := by omega
  have hq : m ≤ (2 * k) * ((m + 2 * k - 1) / (2 * k)) := by
    have hmod := Nat.div_add_mod (m + 2 * k - 1) (2 * k)
    have hlt := Nat.mod_lt (m + 2 * k - 1) h2k
    omega
  have hcast : (((2 * k) * ((m + 2 * k - 1) / (2 * k)) : Nat) : Int) =
      2 * (k : Int) * (((m + 2 * k - 1) / (2 * k) : Nat) : Int) := by
    simp only [natCast_mul_c5]; rfl
  omega

theorem c5_branchL_dCeil_ub {k : Nat} {twoL_M : Int} (hk : 0 < k) (hneg : twoL_M < 0) :
    2 * (k : Int) * (c5_branchL_dCeil k twoL_M : Int) < -twoL_M + 2 * (k : Int) := by
  unfold c5_branchL_dCeil
  let m := (-twoL_M).natAbs
  change 2 * (k : Int) * (((m + 2 * k - 1) / (2 * k) : Nat) : Int) < -twoL_M + 2 * (k : Int)
  have hm : (m : Int) = -twoL_M := by dsimp only [m]; omega
  have hq : (2 * k) * ((m + 2 * k - 1) / (2 * k)) ≤ m + 2 * k - 1 := by
    have hmod := Nat.div_add_mod (m + 2 * k - 1) (2 * k)
    omega
  have hcast : (((2 * k) * ((m + 2 * k - 1) / (2 * k)) : Nat) : Int) =
      2 * (k : Int) * (((m + 2 * k - 1) / (2 * k) : Nat) : Int) := by
    simp only [natCast_mul_c5]; rfl
  omega

theorem c5_branchL_d_le_dCeil_ub {k d : Nat} {twoL_M : Int}
    (hk : 0 < k) (hneg : twoL_M < 0) (hd : d ≤ c5_branchL_dCeil k twoL_M) :
    2 * (k : Int) * (d : Int) < -twoL_M + 2 * (k : Int) := by
  have hub := c5_branchL_dCeil_ub hk hneg
  have hle : 2 * (k : Int) * (d : Int) ≤ 2 * (k : Int) * (c5_branchL_dCeil k twoL_M : Int) :=
    int_mul_le_mul_of_nonneg_left_c5 (by omega) (by omega)
  omega

/-- Exact polynomial positivity for Branch L `w ≠ v_1`:
    `625 * (108L² - 561kL + 150k² + 75L - 400k) = 108δ² + (12759k + 1875)δ + k(15258k - 17500) > 0`. -/
theorem c5_poly_branchL_w {k L : Nat} (hp : LowerCaseParams k L) :
    0 < 108 * ((L : Int) * (L : Int)) - 561 * ((k : Int) * (L : Int)) +
      150 * ((k : Int) * (k : Int)) + 75 * (L : Int) - 400 * (k : Int) := by
  have ⟨δ, hδ0, hδ, hdd, hkd, hkk⟩ := int_delta_of_params hp
  have h1 : 625 * (108 * ((L : Int) * (L : Int))) =
      108 * (15376 * ((k : Int) * (k : Int)) + 248 * ((k : Int) * δ) + δ * δ) := by
    have : 625 * (108 * ((L : Int) * (L : Int))) = 108 * (625 * ((L : Int) * (L : Int))) := by omega
    rw [this, scale625_LL, hδ, sq_124k_add_d]
  have h2 : 625 * (561 * ((k : Int) * (L : Int))) =
      14025 * (124 * ((k : Int) * (k : Int)) + (k : Int) * δ) := by
    have : 625 * (561 * ((k : Int) * (L : Int))) = 561 * (625 * ((k : Int) * (L : Int))) := by omega
    rw [this, scale625_kL, hδ, k_mul_124k_add_d]; omega
  have h3 : 625 * (75 * (L : Int)) = 1875 * (124 * (k : Int) + δ) := by
    have : 625 * (75 * (L : Int)) = 1875 * (25 * (L : Int)) := by omega
    rw [this, hδ]
  have hk26 : (26 : Int) ≤ (k : Int) := by have := hp.hk; omega
  omega

/-- Branch L: every `w ∈ V_tight \ {v_1}` passes in ALL termination states (for `2 k d < -2L M(v_1) + 2k`). -/
theorem c5_branchL_w_margin {k L Ctot d etaw bw b0w cw aw hw eta1 b1 b01 c1 a1 h1 : Nat}
    (hp : LowerCaseParams k L)
    (hetaw : etaw ≤ 1) (haw : aw ≤ hw) (hdw : bw + b0w + cw + hw = L)
    (heta1 : eta1 ≤ 1) (ha1 : a1 ≤ h1) (hd1 : b1 + b01 + c1 + h1 = L)
    (hbal : bw + b1 + Ctot + (k - 2) ≤ L)
    (halpha : 25 * (2 * b1 + c1) < 21 * L)
    (hd_ub : 2 * (k : Int) * (d : Int) < -c5_twoL_M k L eta1 b1 c1 a1 h1 Ctot + 2 * (k : Int)) :
    0 < c5_twoL_M k L etaw bw cw aw hw Ctot - 4 * (k : Int) * (d : Int) := by
  have hmw := c5_twoL_M0_ge_simple hp hetaw haw hdw
  have hm1 := c5_twoL_M0_ge_simple hp heta1 ha1 hd1
  unfold c5_twoL_M at hd_ub ⊢
  have hexp := i_2L_sub_4k (k : Int) (L : Int)
  have hC : 6 * (k : Int) * (Ctot : Int) ≤
      6 * ((k : Int) * (L : Int)) - 6 * ((k : Int) * (k : Int)) + 12 * (k : Int) -
      6 * ((k : Int) * (bw : Int)) - 6 * ((k : Int) * (b1 : Int)) := by
    have hbalZ : (Ctot : Int) ≤ (L : Int) - (k : Int) + 2 - (bw : Int) - (b1 : Int) := by
      have := hp.hk; omega
    have hmul := int_mul_le_mul_of_nonneg_left_c5 hbalZ (by omega : (0 : Int) ≤ 6 * (k : Int))
    have hR : 6 * (k : Int) * ((L : Int) - (k : Int) + 2 - (bw : Int) - (b1 : Int)) =
        6 * ((k : Int) * (L : Int)) - 6 * ((k : Int) * (k : Int)) + 12 * (k : Int) -
        6 * ((k : Int) * (bw : Int)) - 6 * ((k : Int) * (b1 : Int)) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_sub]
      simp only [Int.mul_assoc]; omega
    omega
  have hbw_term : 6 * ((k : Int) * (bw : Int)) - 2 * ((L : Int) - 3 * (k : Int)) * (bw : Int) =
      2 * (6 * (k : Int) - (L : Int)) * (bw : Int) := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.sub_mul,
        i_mc_xy 2 3 6 (k : Int) (bw : Int) (by omega),
        i_mc_xy 2 6 12 (k : Int) (bw : Int) (by omega)]
    omega
  have hbw_nn : 0 ≤ 2 * (6 * (k : Int) - (L : Int)) * (bw : Int) :=
    int_mul_nonneg_c5 (by have := hp.hhigh; omega) (by omega)
  have hb1_dup : 4 * ((L : Int) - 3 * (k : Int)) * (b1 : Int) =
      2 * (2 * ((L : Int) - 3 * (k : Int)) * (b1 : Int)) := by
    rw [Int.mul_assoc 2 ((L : Int) - 3 * (k : Int)), i_mc 2 2 4 _ (by omega), ← Int.mul_assoc 4]
  have hb1_term : 4 * ((L : Int) - 3 * (k : Int)) * (b1 : Int) - 6 * ((k : Int) * (b1 : Int)) =
      (2 * (L : Int) - 9 * (k : Int)) * (2 * (b1 : Int)) := by
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul,
        i_mc_xy 4 3 12 (k : Int) (b1 : Int) (by omega),
        i_m2 2 2 4 (L : Int) (b1 : Int) (by omega),
        i_m2 9 2 18 (k : Int) (b1 : Int) (by omega),
        Int.mul_assoc 4 (L : Int) (b1 : Int)]
    omega
  have h2L9k : (0 : Int) < 2 * (L : Int) - 9 * (k : Int) := by
    have := hp.hlow; have := hp.hk; omega
  have h50b1 : 25 * (2 * (b1 : Int)) < 21 * (L : Int) := by omega
  have hmul_b1 : (2 * (L : Int) - 9 * (k : Int)) * (25 * (2 * (b1 : Int))) <
      (2 * (L : Int) - 9 * (k : Int)) * (21 * (L : Int)) :=
    int_mul_lt_mul_of_pos_left_c5 h50b1 h2L9k
  have hB1 : 25 * ((2 * (L : Int) - 9 * (k : Int)) * (2 * (b1 : Int))) =
      (2 * (L : Int) - 9 * (k : Int)) * (25 * (2 * (b1 : Int))) :=
    (i_m1r 25 _ _).symm
  have hB2 : (2 * (L : Int) - 9 * (k : Int)) * (21 * (L : Int)) =
      42 * ((L : Int) * (L : Int)) - 189 * ((k : Int) * (L : Int)) := by
    rw [Int.sub_mul, i_m2 2 21 42 (L : Int) (L : Int) (by omega),
        i_m2 9 21 189 (k : Int) (L : Int) (by omega)]
  have hpoly := c5_poly_branchL_w hp
  have hkd4 : 4 * (k : Int) * (d : Int) = 2 * (2 * (k : Int) * (d : Int)) := by
    rw [Int.mul_assoc 2 (k : Int), i_mc 2 2 4 _ (by omega), ← Int.mul_assoc 4]
  have hkc6 : 6 * (k : Int) * (Ctot : Int) = 3 * (2 * (k : Int) * (Ctot : Int)) := by
    rw [Int.mul_assoc 2 (k : Int), i_mc 3 2 6 _ (by omega), ← Int.mul_assoc 6]
  omega

/-- Branch L State 2: dropping `d = ⌈(L / k)(-M(v_1))⌉` 3-edges yields nonnegative margin at `v_1`. -/
theorem c5_branchL_state2_margin {k L Ctot d eta1 b1 c1 a1 h1 : Nat}
    (hd_lb : -c5_twoL_M k L eta1 b1 c1 a1 h1 Ctot ≤ 2 * (k : Int) * (d : Int)) :
    0 ≤ c5_twoL_M k L eta1 b1 c1 a1 h1 Ctot + 2 * (k : Int) * (d : Int) := by
  omega

/-- Display `(M-new)` in `2 * L`-scaled integer form: exact cancellation of `± 4 * k * d`! -/
theorem c5_twoL_Mnew_ge_lb {k L eta1 b1 b01 c1 h1 d R_card Ctot : Nat}
    (heta1 : eta1 ≤ 1) (hd1 : b1 + b01 + c1 + h1 = L) :
    2 * ((L : Int) * (L : Int)) - 6 * ((k : Int) * (L : Int)) + (L : Int) -
      2 * ((L : Int) - 2 * (k : Int)) * (b1 : Int) -
      ((L : Int) - 3 * (k : Int)) * (c1 : Int) -
      2 * (k : Int) * ((R_card : Int) + (Ctot : Int)) ≤
    c5_twoL_Mnew k L eta1 b1 c1 h1 d R_card Ctot := by
  unfold c5_twoL_Mnew c5_twoL_B_LP
  have hh1 : (h1 : Int) = (L : Int) - (b1 : Int) - (b01 : Int) - (c1 : Int) := by omega
  have h4b0 : 0 ≤ 4 * ((k : Int) * (b01 : Int)) :=
    int_mul_nonneg_c5 (by omega) (int_mul_nonneg_c5 (by omega) (by omega))
  have hetaL : (L : Int) * (eta1 : Int) ≤ (L : Int) := by
    have := int_mul_le_mul_of_nonneg_left_c5 (by omega : (eta1 : Int) ≤ 1) (by omega : (0 : Int) ≤ (L : Int))
    rwa [Int.mul_one] at this
  have hexp1 : 2 * (L : Int) * ((L : Int) - (k : Int)) =
      2 * ((L : Int) * (L : Int)) - 2 * ((k : Int) * (L : Int)) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc, Int.mul_comm (L : Int) (k : Int)]
  have hexp2 : 4 * (k : Int) * ((h1 : Int) - (d : Int)) =
      4 * ((k : Int) * (L : Int)) - 4 * ((k : Int) * (b1 : Int)) -
      4 * ((k : Int) * (b01 : Int)) - 4 * ((k : Int) * (c1 : Int)) - 4 * ((k : Int) * (d : Int)) := by
    rw [hh1, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    simp only [Int.mul_assoc]
  have hexp3 : 2 * (k : Int) * (2 * (d : Int) + (Ctot : Int)) =
      4 * ((k : Int) * (d : Int)) + 2 * ((k : Int) * (Ctot : Int)) := by
    rw [Int.mul_add, i_m2 2 2 4 (k : Int) (d : Int) (by omega), Int.mul_assoc 2]
  have hexp4 : 2 * ((L : Int) - 2 * (k : Int)) * (b1 : Int) =
      2 * (L : Int) * (b1 : Int) - 4 * ((k : Int) * (b1 : Int)) := by
    rw [Int.mul_sub, Int.sub_mul, i_mc_xy 2 2 4 (k : Int) (b1 : Int) (by omega)]
  have hexp5 : ((L : Int) - 3 * (k : Int)) * (c1 : Int) =
      (L : Int) * (c1 : Int) - 3 * ((k : Int) * (c1 : Int)) := by
    rw [Int.sub_mul, Int.mul_assoc]
  have hexp6 : 2 * (k : Int) * ((R_card : Int) + (Ctot : Int)) =
      2 * (k : Int) * (R_card : Int) + 2 * ((k : Int) * (Ctot : Int)) := by
    rw [Int.mul_add, Int.mul_assoc 2 (k : Int) (Ctot : Int)]
  rw [hexp1, hexp2, hexp3, hexp4, hexp5, hexp6]
  omega

/-- Branch L State 3: `q ≥ 5` is impossible by `(E2)`. -/
theorem c5_branchL_state3_q_ge_5_impossible {k L d Ctot q e2 : Nat}
    (hp : LowerCaseParams k L) (hq : 5 ≤ q) (hd : d ≤ k - 3) (hC : Ctot + (k - 2) ≤ L)
    (hE2 : e2 + (L - 3 * k) * (q - 1) ≤ 2 * d + Ctot) : False := by
  have hmul : (L - 3 * k) * 4 ≤ (L - 3 * k) * (q - 1) :=
    Nat.mul_le_mul_left (L - 3 * k) (by omega)
  have := hp.hk; have := hp.hlow; have := hp.three_k_lt_L
  omega

/-- Exact polynomial positivity for Branch L State 3 `q = 4`:
    `25 * (25L² - 127kL + 33k²) = δ² + 121kδ + 453k² > 0`. -/
theorem c5_poly_branchL_q4 {k L : Nat} (hp : LowerCaseParams k L) :
    0 < 25 * ((L : Int) * (L : Int)) - 127 * ((k : Int) * (L : Int)) + 33 * ((k : Int) * (k : Int)) := by
  have ⟨δ, hδ0, hδ, hdd, hkd, hkk⟩ := int_delta_of_params hp
  have h1 : 25 * (25 * ((L : Int) * (L : Int))) =
      15376 * ((k : Int) * (k : Int)) + 248 * ((k : Int) * δ) + δ * δ := by
    rw [scale25_sq_LL, hδ, sq_124k_add_d]
  have h2 : 25 * (127 * ((k : Int) * (L : Int))) =
      127 * (124 * ((k : Int) * (k : Int)) + (k : Int) * δ) := by
    have : 25 * (127 * ((k : Int) * (L : Int))) = 127 * ((k : Int) * (25 * (L : Int))) := by
      rw [i_m1r 25 (k : Int) (L : Int), ← Int.mul_assoc 127 25, Int.mul_comm 127 25, Int.mul_assoc 25]
    rw [this, hδ, k_mul_124k_add_d]
  have hk26 : (26 : Int) ≤ (k : Int) := by have := hp.hk; omega
  omega

/-- Branch L State 3: `q = 4` contradicts `(M-low)`! -/
theorem c5_branchL_state3_q_eq_4_impossible {k L d Ctot e2 eta1 b1 b01 c1 a1 h1 : Nat}
    (hp : LowerCaseParams k L) (hd : d ≤ k - 3)
    (heta1 : eta1 ≤ 1) (ha1 : a1 ≤ h1) (hd1 : b1 + b01 + c1 + h1 = L)
    (hbal : b1 + Ctot + (k - 2) ≤ L)
    (hfail : c5_twoL_M k L eta1 b1 c1 a1 h1 Ctot < 0)
    (hE2 : e2 + (L - 3 * k) * 3 ≤ 2 * d + Ctot) : False := by
  have hb1_lt : 25 * (b1 : Int) < 2 * (k : Int) := by
    have := hp.hk; have := hp.hlow; have := hp.three_k_lt_L; omega
  have hm := c5_route2_M_low_b1_c1 hp heta1 ha1 hd1 hbal hfail
  have hmul_b1_assoc : 2 * ((L : Int) - 4 * (k : Int)) * (b1 : Int) =
      2 * (((L : Int) - 4 * (k : Int)) * (b1 : Int)) := Int.mul_assoc 2 _ _
  have hc_nn : 0 ≤ (5 * (k : Int) - (L : Int)) * (c1 : Int) :=
    int_mul_nonneg_c5 (by have := hp.hhigh; omega) (by omega)
  have hmul : ((L : Int) - 4 * (k : Int)) * (25 * (b1 : Int)) <
      ((L : Int) - 4 * (k : Int)) * (2 * (k : Int)) :=
    int_mul_lt_mul_of_pos_left_c5 hb1_lt (by have := hp.four_k_lt_L; omega)
  have hL1 : 25 * (((L : Int) - 4 * (k : Int)) * (b1 : Int)) =
      ((L : Int) - 4 * (k : Int)) * (25 * (b1 : Int)) :=
    (i_m1r 25 _ _).symm
  have hR1 : ((L : Int) - 4 * (k : Int)) * (2 * (k : Int)) =
      2 * ((k : Int) * (L : Int)) - 8 * ((k : Int) * (k : Int)) := by
    rw [Int.sub_mul, i_m1rs 2 (L : Int) (k : Int), i_m2 4 2 8 (k : Int) (k : Int) (by omega)]
  have hpoly := c5_poly_branchL_q4 hp
  omega

/-- Exact polynomial positivity for Branch L State 3 (`|R| ≤ k`):
    `625 * (29L² - 137kL + 25L - 100k) = 29δ² + (3767k + 625)δ + 21204k² + 15000k > 0`. -/
theorem c5_poly_branchL_R_le_k {k L : Nat} (hp : LowerCaseParams k L) :
    0 < 29 * ((L : Int) * (L : Int)) - 137 * ((k : Int) * (L : Int)) +
      25 * (L : Int) - 100 * (k : Int) := by
  have ⟨δ, hδ0, hδ, hdd, hkd, hkk⟩ := int_delta_of_params hp
  have h1 : 625 * (29 * ((L : Int) * (L : Int))) =
      29 * (15376 * ((k : Int) * (k : Int)) + 248 * ((k : Int) * δ) + δ * δ) := by
    have : 625 * (29 * ((L : Int) * (L : Int))) = 29 * (625 * ((L : Int) * (L : Int))) := by omega
    rw [this, scale625_LL, hδ, sq_124k_add_d]
  have h2 : 625 * (137 * ((k : Int) * (L : Int))) =
      3425 * (124 * ((k : Int) * (k : Int)) + (k : Int) * δ) := by
    have : 625 * (137 * ((k : Int) * (L : Int))) = 137 * (625 * ((k : Int) * (L : Int))) := by omega
    rw [this, scale625_kL, hδ, k_mul_124k_add_d]; omega
  have h3 : 625 * (25 * (L : Int)) = 625 * (124 * (k : Int) + δ) := by rw [hδ]
  have hk26 : (26 : Int) ≤ (k : Int) := by have := hp.hk; omega
  omega

/-- Branch L State 3 (`R = ∅`, or `q = 2`, or `q = 3` with 3-part edge): `|R| ≤ k → 0 < M_new(v_1)`. -/
theorem c5_branchL_state3_R_le_k_margin {k L Ctot d R_card eta1 b1 b01 c1 h1 : Nat}
    (hp : LowerCaseParams k L) (heta1 : eta1 ≤ 1) (hd1 : b1 + b01 + c1 + h1 = L)
    (hbal : b1 + Ctot + (k - 2) ≤ L) (hR : R_card ≤ k)
    (halpha : 25 * (2 * b1 + c1) < 21 * L) :
    0 < c5_twoL_Mnew k L eta1 b1 c1 h1 d R_card Ctot := by
  have hlb := c5_twoL_Mnew_ge_lb (k := k) (d := d) (R_card := R_card) (Ctot := Ctot) heta1 hd1
  have hRC : 2 * (k : Int) * ((R_card : Int) + (Ctot : Int)) ≤
      2 * ((k : Int) * (L : Int)) + 4 * (k : Int) - 2 * ((k : Int) * (b1 : Int)) := by
    have hZ : (R_card : Int) + (Ctot : Int) ≤ (L : Int) + 2 - (b1 : Int) := by
      have := hp.hk; omega
    have hmul := int_mul_le_mul_of_nonneg_left_c5 hZ (by omega : (0 : Int) ≤ 2 * (k : Int))
    have hR' : 2 * (k : Int) * ((L : Int) + 2 - (b1 : Int)) =
        2 * ((k : Int) * (L : Int)) + 4 * (k : Int) - 2 * ((k : Int) * (b1 : Int)) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_assoc 2 (k : Int) (L : Int),
          Int.mul_assoc 2 (k : Int) (b1 : Int)]
      omega
    omega
  have hcomb : 2 * ((L : Int) - 2 * (k : Int)) * (b1 : Int) +
      ((L : Int) - 3 * (k : Int)) * (c1 : Int) - 2 * ((k : Int) * (b1 : Int)) =
      ((L : Int) - 3 * (k : Int)) * (2 * (b1 : Int) + (c1 : Int)) := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    rw [i_mc_xy 2 2 4 (k : Int) (b1 : Int) (by omega),
        i_m1r 2 (L : Int) (b1 : Int), ← Int.mul_assoc 2 (L : Int) (b1 : Int),
        i_m2 3 2 6 (k : Int) (b1 : Int) (by omega),
        Int.mul_assoc 3 (k : Int) (c1 : Int)]
    omega
  have hmul : ((L : Int) - 3 * (k : Int)) * (25 * (2 * (b1 : Int) + (c1 : Int))) <
      ((L : Int) - 3 * (k : Int)) * (21 * (L : Int)) :=
    int_mul_lt_mul_of_pos_left_c5 (by omega) (by have := hp.three_k_lt_L; omega)
  have hA1 : 25 * (((L : Int) - 3 * (k : Int)) * (2 * (b1 : Int) + (c1 : Int))) =
      ((L : Int) - 3 * (k : Int)) * (25 * (2 * (b1 : Int) + (c1 : Int))) :=
    (i_m1r 25 _ _).symm
  have hA2 : ((L : Int) - 3 * (k : Int)) * (21 * (L : Int)) =
      21 * ((L : Int) * (L : Int)) - 63 * ((k : Int) * (L : Int)) := by
    rw [Int.sub_mul, i_m1r 21 (L : Int) (L : Int), i_m2 3 21 63 (k : Int) (L : Int) (by omega)]
  have hpoly := c5_poly_branchL_R_le_k hp
  omega

/-- Exact polynomial positivity for Branch L State 3 (`q = 3`, 2-part `R`):
    `625 * (58L² - 232kL - 250k² + 25L + 100k) = 58δ² + (8584k + 625)δ + 16358k² + 140000k > 0`. -/
theorem c5_poly_branchL_q3_2part {k L : Nat} (hp : LowerCaseParams k L) :
    0 < 58 * ((L : Int) * (L : Int)) - 232 * ((k : Int) * (L : Int)) -
      250 * ((k : Int) * (k : Int)) + 25 * (L : Int) + 100 * (k : Int) := by
  have ⟨δ, hδ0, hδ, hdd, hkd, hkk⟩ := int_delta_of_params hp
  have h1 : 625 * (58 * ((L : Int) * (L : Int))) =
      58 * (15376 * ((k : Int) * (k : Int)) + 248 * ((k : Int) * δ) + δ * δ) := by
    have : 625 * (58 * ((L : Int) * (L : Int))) = 58 * (625 * ((L : Int) * (L : Int))) := by omega
    rw [this, scale625_LL, hδ, sq_124k_add_d]
  have h2 : 625 * (232 * ((k : Int) * (L : Int))) =
      5800 * (124 * ((k : Int) * (k : Int)) + (k : Int) * δ) := by
    have : 625 * (232 * ((k : Int) * (L : Int))) = 232 * (625 * ((k : Int) * (L : Int))) := by omega
    rw [this, scale625_kL, hδ, k_mul_124k_add_d]; omega
  have h3 : 625 * (25 * (L : Int)) = 625 * (124 * (k : Int) + δ) := by rw [hδ]
  have hk26 : (26 : Int) ≤ (k : Int) := by have := hp.hk; omega
  omega

/-- Branch L State 3 (`q = 3`, 2-part `R`): `0 < M_new(v_1)`. -/
theorem c5_branchL_state3_q3_2part_margin {k L Ctot d e2 R_card eta1 b1 b01 c1 a1 h1 : Nat}
    (hp : LowerCaseParams k L) (hd : d ≤ k - 3)
    (heta1 : eta1 ≤ 1) (ha1 : a1 ≤ h1) (hd1 : b1 + b01 + c1 + h1 = L)
    (hbal : b1 + Ctot + (k - 2) ≤ L)
    (hfail : c5_twoL_M k L eta1 b1 c1 a1 h1 Ctot < 0)
    (halpha : 25 * (2 * b1 + c1) < 21 * L)
    (hR : R_card ≤ e2) (hE2 : e2 + (L - 3 * k) * 2 ≤ 2 * d + Ctot) :
    0 < c5_twoL_Mnew k L eta1 b1 c1 h1 d R_card Ctot := by
  have hlb := c5_twoL_Mnew_ge_lb (k := k) (d := d) (R_card := R_card) (Ctot := Ctot) heta1 hd1
  have hRC_Z : (R_card : Int) + (Ctot : Int) ≤ 6 * (k : Int) - 2 - 2 * (b1 : Int) := by
    have := hp.hk; have := hp.three_k_lt_L; omega
  have hRC : 2 * (k : Int) * ((R_card : Int) + (Ctot : Int)) ≤
      12 * ((k : Int) * (k : Int)) - 4 * (k : Int) - 4 * ((k : Int) * (b1 : Int)) := by
    have hmul := int_mul_le_mul_of_nonneg_left_c5 hRC_Z (by omega : (0 : Int) ≤ 2 * (k : Int))
    have hR' : 2 * (k : Int) * (6 * (k : Int) - 2 - 2 * (b1 : Int)) =
        12 * ((k : Int) * (k : Int)) - 4 * (k : Int) - 4 * ((k : Int) * (b1 : Int)) := by
      rw [Int.mul_sub, Int.mul_sub,
          i_m2 2 6 12 (k : Int) (k : Int) (by omega),
          i_m2 2 2 4 (k : Int) (b1 : Int) (by omega)]
      omega
    omega
  have hcomb : 2 * ((L : Int) - 2 * (k : Int)) * (b1 : Int) +
      ((L : Int) - 3 * (k : Int)) * (c1 : Int) - 4 * ((k : Int) * (b1 : Int)) =
      ((L : Int) - 4 * (k : Int)) * (2 * (b1 : Int) + (c1 : Int)) + (k : Int) * (c1 : Int) := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    rw [i_mc_xy 2 2 4 (k : Int) (b1 : Int) (by omega),
        i_m1r 2 (L : Int) (b1 : Int), ← Int.mul_assoc 2 (L : Int) (b1 : Int),
        i_m2 4 2 8 (k : Int) (b1 : Int) (by omega),
        Int.mul_assoc 3 (k : Int) (c1 : Int),
        Int.mul_assoc 4 (k : Int) (c1 : Int)]
    omega
  have hmul : ((L : Int) - 4 * (k : Int)) * (25 * (2 * (b1 : Int) + (c1 : Int))) <
      ((L : Int) - 4 * (k : Int)) * (21 * (L : Int)) :=
    int_mul_lt_mul_of_pos_left_c5 (by omega) (by have := hp.four_k_lt_L; omega)
  have hA1 : 25 * (((L : Int) - 4 * (k : Int)) * (2 * (b1 : Int) + (c1 : Int))) =
      ((L : Int) - 4 * (k : Int)) * (25 * (2 * (b1 : Int) + (c1 : Int))) :=
    (i_m1r 25 _ _).symm
  have hA2 : ((L : Int) - 4 * (k : Int)) * (21 * (L : Int)) =
      21 * ((L : Int) * (L : Int)) - 84 * ((k : Int) * (L : Int)) := by
    rw [Int.sub_mul, i_m1r 21 (L : Int) (L : Int), i_m2 4 21 84 (k : Int) (L : Int) (by omega)]
  have hc1_ub := c5_route2_M_low_c1_ub hp heta1 ha1 hd1 hbal hfail halpha
  have hpoly := c5_poly_branchL_q3_2part hp
  omega

/-! ## Section 3: Exact `Q`-Valued Definitions and `2 * L` Scaling Bridges -/

/-- Fractional vertex LP budget `B_v^LP = (L - k) - eta2/2 - bUsed - c/2`. -/
def c5_Bv_LP_Q (k L eta2 bUsed c : Nat) : Q :=
  (Q.ofNat L - Q.ofNat k) - Q.ofNat eta2 / Q.ofNat 2 - Q.ofNat bUsed - Q.ofNat c / Q.ofNat 2

/-- Standard fractional vertex load `L_v(z) = (4kh + 2ka + kc) / (2L)`. -/
def c5_Lv_z_Q (k L a h c : Nat) : Q :=
  Q.ofNat (c5_L2_scaled k a h c) / Q.ofNat (2 * L)

/-- Route 1 vertex margin `M_0(v) = B_v^LP - L_v(z)` in `Q`. -/
def c5_M0_Q (k L eta2 bUsed c a h : Nat) : Q :=
  c5_Bv_LP_Q k L eta2 bUsed c - c5_Lv_z_Q k L a h c

/-- Route 2 standard deficit `(k / L) * Ctot - 1` in `Q`. -/
def c5_defR2_Q (k L Ctot : Nat) : Q :=
  Q.ofNat (k * Ctot) / Q.ofNat L - 1

/-- Standard matroid-union deficit bound `max(0, (k / L) * Ctot - 1)` in `Q`. -/
def c5_defStd_Q (k L Ctot : Nat) : Q :=
  Q.max 0 (c5_defR2_Q k L Ctot)

/-- Route 2 vertex margin `M(v) = M_0(v) - ((k / L) * Ctot - 1)` in `Q`. -/
def c5_M_Q (k L eta2 bUsed c a h Ctot : Nat) : Q :=
  c5_M0_Q k L eta2 bUsed c a h - c5_defR2_Q k L Ctot

/-- Branch H Deficit 2: `(1 - α̃) k = k - (k / L)(2 b_1 + c_1)` in `Q`. -/
def c5_defH2_Q (k L b1 c1 : Nat) : Q :=
  Q.ofNat k - Q.ofNat (k * (2 * b1 + c1)) / Q.ofNat L

/-- Branch H Deficit 3: `(1 - α̃) k + (k / L) C'_tot - 1` in `Q`. -/
def c5_defH3_Q (k L b1 c1 C'tot : Nat) : Q :=
  c5_defH2_Q k L b1 c1 + (Q.ofNat (k * C'tot) / Q.ofNat L - 1)

/-- Branch H unified deficit bound `max(defH2, defH3, defR2)` in `Q`. -/
def c5_defH_Q (k L b1 c1 C'tot Ctot : Nat) : Q :=
  Q.max (c5_defH2_Q k L b1 c1) (Q.max (c5_defH3_Q k L b1 c1 C'tot) (c5_defR2_Q k L Ctot))

/-- Branch L dropped-`d` deficit bound `(k / L)(2 d + Ctot) - 1` in `Q`. -/
def c5_defL_Q (k L d Ctot : Nat) : Q :=
  Q.ofNat (k * (2 * d + Ctot)) / Q.ofNat L - 1

/-- Branch L State 3 post-drop margin `M_new(v_1)` in `Q`. -/
def c5_Mnew_Q (k L eta2 b1 c1 h1 d R_card Ctot : Nat) : Q :=
  c5_Bv_LP_Q k L eta2 b1 c1 -
  (Q.ofNat (4 * k * (h1 - d) + 2 * k * R_card + k * c1) / Q.ofNat (2 * L)) -
  c5_defL_Q k L d Ctot

private theorem q_twoL_pos {L : Nat} (hL : 0 < L) : (0 : Q) < Q.ofNat (2 * L) :=
  Q.ofNat_pos (by omega)

private theorem q_two_ne_zero : Q.ofNat 2 ≠ 0 :=
  (Q.ne_of_lt (Q.ofNat_pos (by omega : 0 < 2))).symm

private theorem q_L_ne_zero {L : Nat} (hL : 0 < L) : Q.ofNat L ≠ 0 :=
  (Q.ne_of_lt (Q.ofNat_pos hL)).symm

private theorem q_twoL_ne_zero {L : Nat} (hL : 0 < L) : Q.ofNat (2 * L) ≠ 0 :=
  (Q.ne_of_lt (q_twoL_pos hL)).symm

private theorem q_twoL_mul_div_two (L : Nat) (a : Q) :
    Q.ofNat (2 * L) * (a / Q.ofNat 2) = Q.ofNat L * a := by
  rw [Q.ofNat_mul, Q.mul_comm (Q.ofNat 2) (Q.ofNat L), Q.mul_assoc,
      Q.div_mul_cancel q_two_ne_zero]

private theorem q_twoL_mul_div_L {L : Nat} (hL : 0 < L) (a : Q) :
    Q.ofNat (2 * L) * (a / Q.ofNat L) = Q.ofNat 2 * a := by
  rw [Q.ofNat_mul, Q.mul_assoc, Q.div_mul_cancel (q_L_ne_zero hL)]

private theorem q_twoL_mul_div_twoL {L : Nat} (hL : 0 < L) (a : Q) :
    Q.ofNat (2 * L) * (a / Q.ofNat (2 * L)) = a :=
  Q.div_mul_cancel (q_twoL_ne_zero hL)

/-- Standard weight sum form of `c5_Lv_z_Q`: `(3k/L) a + (2k/L)(h - a) + (k/(2L)) c`. -/
theorem c5_Lv_z_Q_eq_weights {k L a h c : Nat} (hL : 0 < L) (hah : a ≤ h) :
    c5_Lv_z_Q k L a h c =
      (Q.ofNat (3 * k) / Q.ofNat L) * Q.ofNat a +
      (Q.ofNat (2 * k) / Q.ofNat L) * Q.ofNat (h - a) +
      (Q.ofNat k / Q.ofNat (2 * L)) * Q.ofNat c := by
  have hmul : Q.ofNat (2 * L) * c5_Lv_z_Q k L a h c =
      Q.ofNat (2 * L) *
        ((Q.ofNat (3 * k) / Q.ofNat L) * Q.ofNat a +
         (Q.ofNat (2 * k) / Q.ofNat L) * Q.ofNat (h - a) +
         (Q.ofNat k / Q.ofNat (2 * L)) * Q.ofNat c) := by
    unfold c5_Lv_z_Q c5_L2_scaled
    rw [q_twoL_mul_div_twoL hL, Q.left_distrib, Q.left_distrib,
        ← Q.mul_assoc, q_twoL_mul_div_L hL,
        ← Q.mul_assoc, q_twoL_mul_div_L hL,
        ← Q.mul_assoc, q_twoL_mul_div_twoL hL]
    rw [← Q.ofNat_mul, ← Q.ofNat_mul, ← Q.ofNat_mul, ← Q.ofNat_mul, ← Q.ofNat_mul,
        ← Q.ofNat_add, ← Q.ofNat_add]
    congr 1
    have h4 : 2 * (2 * k) = 4 * k := by omega
    have hsub : 4 * k * (h - a) + 4 * k * a = 4 * k * h := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hah]
    have h32 : 2 * (3 * k) * a = 4 * k * a + 2 * k * a := by
      have h6 : 2 * (3 * k) = 4 * k + 2 * k := by omega
      rw [h6, Nat.add_mul]
    rw [h4]
    omega
  have hinv := congrArg (Q.inv (Q.ofNat (2 * L)) * ·) hmul
  rw [← Q.mul_assoc, ← Q.mul_assoc, Q.inv_mul_cancel (q_twoL_ne_zero hL),
      Q.one_mul, Q.one_mul] at hinv
  exact hinv

theorem c5_twoL_mul_Bv_LP_Q (k L eta2 bUsed c : Nat) :
    Q.ofNat (2 * L) * c5_Bv_LP_Q k L eta2 bUsed c = qOfInt (c5_twoL_B_LP k L eta2 bUsed c) := by
  unfold c5_Bv_LP_Q c5_twoL_B_LP
  rw [Q.mul_sub, Q.mul_sub, Q.mul_sub, q_twoL_mul_div_two, q_twoL_mul_div_two]
  simp only [qOfInt_sub, qOfInt_mul, qOfInt_ofNat, qOfInt_two]
  rw [Q.ofNat_mul 2 L]

theorem c5_twoL_mul_Lv_z_Q {k L a h c : Nat} (hL : 0 < L) :
    Q.ofNat (2 * L) * c5_Lv_z_Q k L a h c = qOfInt (c5_L2_scaled k a h c : Int) := by
  unfold c5_Lv_z_Q
  rw [q_twoL_mul_div_twoL hL, qOfInt_ofNat]

theorem c5_twoL_mul_M0_Q {k L eta2 bUsed c a h : Nat} (hL : 0 < L) :
    Q.ofNat (2 * L) * c5_M0_Q k L eta2 bUsed c a h = qOfInt (c5_twoL_M0 k L eta2 bUsed c a h) := by
  unfold c5_M0_Q c5_twoL_M0
  rw [Q.mul_sub, c5_twoL_mul_Bv_LP_Q, c5_twoL_mul_Lv_z_Q hL, qOfInt_sub]

theorem c5_twoL_mul_defR2_Q {k L Ctot : Nat} (hL : 0 < L) :
    Q.ofNat (2 * L) * c5_defR2_Q k L Ctot = qOfInt (2 * (k : Int) * (Ctot : Int) - 2 * (L : Int)) := by
  unfold c5_defR2_Q
  rw [Q.mul_sub, q_twoL_mul_div_L hL, Q.mul_one]
  simp only [qOfInt_sub, qOfInt_mul, qOfInt_ofNat, qOfInt_two]
  rw [Q.ofNat_mul k Ctot, Q.ofNat_mul 2 L, Q.mul_assoc]

theorem c5_twoL_mul_defStd_Q {k L Ctot : Nat} (hL : 0 < L) :
    Q.ofNat (2 * L) * c5_defStd_Q k L Ctot = qOfInt (c5_defStd_twoL k L Ctot) := by
  unfold c5_defStd_Q c5_defStd_twoL Q.max
  have hiff : ((0 : Q) ≤ c5_defR2_Q k L Ctot) ↔ (L ≤ k * Ctot) := by
    rw [q_le_iff_mul_le_mul_left (q_twoL_pos hL), Q.mul_zero, c5_twoL_mul_defR2_Q hL,
        qOfInt_nonneg_iff]
    have hm : ((k * Ctot : Nat) : Int) = (k : Int) * (Ctot : Int) := natCast_mul_c5 k Ctot
    have h2 : 2 * (k : Int) * (Ctot : Int) = 2 * ((k : Int) * (Ctot : Int)) := Int.mul_assoc 2 _ _
    omega
  by_cases hle : k * Ctot ≤ L
  · by_cases heq : k * Ctot = L
    · have h0 : (0 : Q) ≤ c5_defR2_Q k L Ctot := hiff.mpr (by omega)
      simp only [hle, h0, ↓reduceIte]
      rw [c5_twoL_mul_defR2_Q hL]
      have hz : 2 * (k : Int) * (Ctot : Int) - 2 * (L : Int) = 0 := by
        have hm : ((k * Ctot : Nat) : Int) = (k : Int) * (Ctot : Int) := natCast_mul_c5 k Ctot
        have h2 : 2 * (k : Int) * (Ctot : Int) = 2 * ((k : Int) * (Ctot : Int)) := Int.mul_assoc 2 _ _
        omega
      rw [hz]
    · have hnot : ¬ ((0 : Q) ≤ c5_defR2_Q k L Ctot) := fun h => by have := hiff.mp h; omega
      simp only [hle, hnot, ↓reduceIte, Q.mul_zero, qOfInt_zero]
  · have h0 : (0 : Q) ≤ c5_defR2_Q k L Ctot := hiff.mpr (by omega)
    simp only [hle, h0, ↓reduceIte, c5_twoL_mul_defR2_Q hL]

theorem c5_twoL_mul_M_Q {k L eta2 bUsed c a h Ctot : Nat} (hL : 0 < L) :
    Q.ofNat (2 * L) * c5_M_Q k L eta2 bUsed c a h Ctot =
      qOfInt (c5_twoL_M k L eta2 bUsed c a h Ctot) := by
  unfold c5_M_Q c5_twoL_M
  rw [Q.mul_sub, c5_twoL_mul_M0_Q hL, c5_twoL_mul_defR2_Q hL, ← qOfInt_sub]

theorem c5_twoL_mul_defH2_Q {k L b1 c1 : Nat} (hL : 0 < L) :
    Q.ofNat (2 * L) * c5_defH2_Q k L b1 c1 =
      qOfInt (2 * (k : Int) * (L : Int) - 2 * (k : Int) * (2 * (b1 : Int) + (c1 : Int))) := by
  unfold c5_defH2_Q
  rw [Q.mul_sub, q_twoL_mul_div_L hL]
  simp only [qOfInt_sub, qOfInt_mul, qOfInt_add, qOfInt_ofNat, qOfInt_two]
  rw [Q.ofNat_mul 2 L, Q.ofNat_mul k (2 * b1 + c1), Q.ofNat_add (2 * b1) c1, Q.ofNat_mul 2 b1,
      Q.mul_assoc (Q.ofNat 2) (Q.ofNat L) (Q.ofNat k), Q.mul_comm (Q.ofNat L) (Q.ofNat k),
      ← Q.mul_assoc (Q.ofNat 2) (Q.ofNat k) (Q.ofNat L), ← Q.mul_assoc (Q.ofNat 2) (Q.ofNat k)]

theorem c5_twoL_mul_defH3_Q {k L b1 c1 C'tot : Nat} (hL : 0 < L) :
    Q.ofNat (2 * L) * c5_defH3_Q k L b1 c1 C'tot =
      qOfInt (2 * (k : Int) * (L : Int) - 2 * (k : Int) * (2 * (b1 : Int) + (c1 : Int)) +
              2 * (k : Int) * (C'tot : Int) - 2 * (L : Int)) := by
  unfold c5_defH3_Q
  have h1 : Q.ofNat (2 * L) * (Q.ofNat (k * C'tot) / Q.ofNat L - 1) =
      qOfInt (2 * (k : Int) * (C'tot : Int) - 2 * (L : Int)) :=
    c5_twoL_mul_defR2_Q hL
  rw [Q.left_distrib, c5_twoL_mul_defH2_Q hL, h1, ← qOfInt_add]
  congr 1; omega

theorem c5_twoL_mul_defL_Q {k L d Ctot : Nat} (hL : 0 < L) :
    Q.ofNat (2 * L) * c5_defL_Q k L d Ctot =
      qOfInt (2 * (k : Int) * (2 * (d : Int) + (Ctot : Int)) - 2 * (L : Int)) := by
  unfold c5_defL_Q
  rw [Q.mul_sub, q_twoL_mul_div_L hL, Q.mul_one]
  simp only [qOfInt_sub, qOfInt_mul, qOfInt_add, qOfInt_ofNat, qOfInt_two]
  rw [Q.ofNat_mul k (2 * d + Ctot), Q.ofNat_add (2 * d) Ctot, Q.ofNat_mul 2 d,
      Q.ofNat_mul 2 L, ← Q.mul_assoc (Q.ofNat 2) (Q.ofNat k)]

theorem c5_twoL_mul_Mnew_Q {k L eta2 b1 c1 h1 d R_card Ctot : Nat}
    (hL : 0 < L) (hd : d ≤ h1) :
    Q.ofNat (2 * L) * c5_Mnew_Q k L eta2 b1 c1 h1 d R_card Ctot =
      qOfInt (c5_twoL_Mnew k L eta2 b1 c1 h1 d R_card Ctot) := by
  unfold c5_Mnew_Q c5_twoL_Mnew
  rw [Q.mul_sub, Q.mul_sub, c5_twoL_mul_Bv_LP_Q, q_twoL_mul_div_twoL hL, c5_twoL_mul_defL_Q hL]
  have hcast : ((4 * k * (h1 - d) + 2 * k * R_card + k * c1 : Nat) : Int) =
      4 * (k : Int) * ((h1 : Int) - (d : Int)) + 2 * (k : Int) * (R_card : Int) + (k : Int) * (c1 : Int) := by
    have hsub : ((h1 - d : Nat) : Int) = (h1 : Int) - (d : Int) := by omega
    simp only [natCast_add_c5, natCast_mul_c5, hsub]; rfl
  rw [← qOfInt_ofNat, hcast, ← qOfInt_sub, ← qOfInt_sub]

/-! ### Exact Order Equivalence Bridges (`Q ↔ Int`) -/

theorem c5_M0_Q_nonneg_iff {k L eta2 bUsed c a h : Nat} (hL : 0 < L) :
    0 ≤ c5_M0_Q k L eta2 bUsed c a h ↔ 0 ≤ c5_twoL_M0 k L eta2 bUsed c a h := by
  rw [q_le_iff_mul_le_mul_left (q_twoL_pos hL), Q.mul_zero, c5_twoL_mul_M0_Q hL, qOfInt_nonneg_iff]

theorem c5_M0_Q_neg_iff {k L eta2 bUsed c a h : Nat} (hL : 0 < L) :
    c5_M0_Q k L eta2 bUsed c a h < 0 ↔ c5_twoL_M0 k L eta2 bUsed c a h < 0 := by
  rw [q_lt_iff_mul_lt_mul_left (q_twoL_pos hL), Q.mul_zero, c5_twoL_mul_M0_Q hL,
      ← qOfInt_zero, qOfInt_lt_iff]

theorem c5_M_Q_nonneg_iff {k L eta2 bUsed c a h Ctot : Nat} (hL : 0 < L) :
    0 ≤ c5_M_Q k L eta2 bUsed c a h Ctot ↔ 0 ≤ c5_twoL_M k L eta2 bUsed c a h Ctot := by
  rw [q_le_iff_mul_le_mul_left (q_twoL_pos hL), Q.mul_zero, c5_twoL_mul_M_Q hL, qOfInt_nonneg_iff]

theorem c5_M_Q_neg_iff {k L eta2 bUsed c a h Ctot : Nat} (hL : 0 < L) :
    c5_M_Q k L eta2 bUsed c a h Ctot < 0 ↔ c5_twoL_M k L eta2 bUsed c a h Ctot < 0 := by
  rw [q_lt_iff_mul_lt_mul_left (q_twoL_pos hL), Q.mul_zero, c5_twoL_mul_M_Q hL,
      ← qOfInt_zero, qOfInt_lt_iff]

theorem c5_defStd_Q_le_M0_iff {k L eta2 bUsed c a h Ctot : Nat} (hL : 0 < L) :
    c5_defStd_Q k L Ctot ≤ c5_M0_Q k L eta2 bUsed c a h ↔
      c5_defStd_twoL k L Ctot ≤ c5_twoL_M0 k L eta2 bUsed c a h := by
  rw [q_le_iff_mul_le_mul_left (q_twoL_pos hL), c5_twoL_mul_defStd_Q hL,
      c5_twoL_mul_M0_Q hL, qOfInt_le_iff]

theorem c5_defH2_Q_lt_M0_iff {k L eta2 bUsed c a h b1 c1 : Nat} (hL : 0 < L) :
    c5_defH2_Q k L b1 c1 < c5_M0_Q k L eta2 bUsed c a h ↔
      0 < c5_twoL_M0 k L eta2 bUsed c a h -
        (2 * (k : Int) * (L : Int) - 2 * (k : Int) * (2 * (b1 : Int) + (c1 : Int))) := by
  rw [q_lt_iff_mul_lt_mul_left (q_twoL_pos hL), c5_twoL_mul_defH2_Q hL,
      c5_twoL_mul_M0_Q hL, qOfInt_lt_iff]
  omega

theorem c5_defH3_Q_lt_M0_iff {k L eta2 bUsed c a h b1 c1 C'tot : Nat} (hL : 0 < L) :
    c5_defH3_Q k L b1 c1 C'tot < c5_M0_Q k L eta2 bUsed c a h ↔
      0 < c5_twoL_M0 k L eta2 bUsed c a h -
        (2 * (k : Int) * (L : Int) - 2 * (k : Int) * (2 * (b1 : Int) + (c1 : Int)) +
         2 * (k : Int) * (C'tot : Int) - 2 * (L : Int)) := by
  rw [q_lt_iff_mul_lt_mul_left (q_twoL_pos hL), c5_twoL_mul_defH3_Q hL,
      c5_twoL_mul_M0_Q hL, qOfInt_lt_iff]
  omega

theorem c5_defL_Q_lt_M0_iff {k L eta2 bUsed c a h d Ctot : Nat} (hL : 0 < L) :
    c5_defL_Q k L d Ctot < c5_M0_Q k L eta2 bUsed c a h ↔
      0 < c5_twoL_M k L eta2 bUsed c a h Ctot - 4 * (k : Int) * (d : Int) := by
  rw [q_lt_iff_mul_lt_mul_left (q_twoL_pos hL), c5_twoL_mul_defL_Q hL,
      c5_twoL_mul_M0_Q hL, qOfInt_lt_iff]
  unfold c5_twoL_M
  have hexp : 2 * (k : Int) * (2 * (d : Int) + (Ctot : Int)) =
      4 * (k : Int) * (d : Int) + 2 * (k : Int) * (Ctot : Int) := by
    rw [Int.mul_add, i_m2 2 2 4 (k : Int) (d : Int) (by omega), ← Int.mul_assoc 4 (k : Int) (d : Int)]
  omega

theorem c5_Mnew_Q_pos_iff {k L eta2 b1 c1 h1 d R_card Ctot : Nat}
    (hL : 0 < L) (hd : d ≤ h1) :
    0 < c5_Mnew_Q k L eta2 b1 c1 h1 d R_card Ctot ↔
      0 < c5_twoL_Mnew k L eta2 b1 c1 h1 d R_card Ctot := by
  rw [q_lt_iff_mul_lt_mul_left (q_twoL_pos hL), Q.mul_zero, c5_twoL_mul_Mnew_Q hL hd,
      qOfInt_pos_iff]

/-! ## Section 4: Step 5.1 Structural Theorems on `ChildAtomInstance k L n' M` -/

/-! ### 4.1 Private `listSum` / `countP` Helpers -/

private theorem c5_listSum_finRange_single_le {n : Nat} (f : Fin n → Nat) (a : Fin n) :
    f a ≤ listSum (List.finRange n) f := by
  rw [← listSum_finRange_ite_beq a f]
  apply listSum_le
  intro i _
  cases (i == a) <;> simp

private theorem c5_listSum_finRange_pair_le {n : Nat} (f : Fin n → Nat) {a b : Fin n}
    (hab : a ≠ b) : f a + f b ≤ listSum (List.finRange n) f := by
  rw [← listSum_finRange_ite_beq a f, ← listSum_finRange_ite_beq b f, ← listSum_add]
  apply listSum_le
  intro i _
  cases ha : (i == a) <;> cases hb : (i == b)
  · simp
  · simp
  · simp
  · exact absurd ((beq_iff_eq.mp ha).symm.trans (beq_iff_eq.mp hb)) hab

private theorem c5_listSum_finRange_compl_beq {n : Nat} (a : Fin n) (f : Fin n → Nat) :
    listSum (List.finRange n) (fun i => if !(i == a) then f i else 0) + f a =
      listSum (List.finRange n) f := by
  rw [← listSum_finRange_ite_beq a f, ← listSum_add]
  apply listSum_congr
  intro i _
  cases (i == a) <;> simp

private theorem c5_countP_split_disj {α : Type u} (l : List α) (p q : α → Bool)
    (hdisj : ∀ a ∈ l, p a = true → q a = false) :
    l.countP (fun a => p a || q a) = l.countP p + l.countP q := by
  rw [← listSum_b2n, ← listSum_b2n, ← listSum_b2n, ← listSum_add]
  apply listSum_congr
  intro a ha
  cases hp : p a
  · simp [b2n]
  · rw [hdisj a ha hp]; simp [b2n]

private theorem c5_setCard_compl_singleton {n : Nat} (v : Fin n) :
    setCard (setCompl (fun x : Fin n => x == v)) = n - 1 := by
  have hsum : setCard (setCompl (fun x : Fin n => x == v)) + setCard (fun x : Fin n => x == v) = n := by
    unfold setCard setCompl
    rw [← listSum_b2n, ← listSum_b2n, ← listSum_add]
    have h1 : listSum (List.finRange n) (fun x => b2n (!(x == v)) + b2n (x == v)) =
        listSum (List.finRange n) (fun _ => 1) := by
      apply listSum_congr
      intro x _
      cases (x == v) <;> rfl
    rw [h1, listSum_const, List.length_finRange, Nat.mul_one]
  have h1 : setCard (fun x : Fin n => x == v) = 1 := countP_finRange_beq v
  omega

/-! ### 4.2 Vertex & Global Parameters on `ChildAtomInstance k L n' M` -/

/-- Unused boundary 2-edges `b_{0, v}` at `v`. -/
def c5_b0 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  inst.b2FreeAt v

/-- Total boundary 2-edges `b_v = b_v^{used} + b_{0, v}` at `v`. -/
def c5_bv {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  inst.bUsed v + inst.b2FreeAt v

/-- Used boundary 3-edges `c_v = |Q_v|` at `v`. -/
def c5_cv {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  inst.totalQ v

/-- Unused boundary 3-edges `c_{0, v} = |I_0^(3) ∩ δ(v)|` at `v`. -/
def c5_c0v {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h => match inst.kind h with | .i0_3 => inst.inc h v | _ => false)

/-- Internal 3-edges `a_v = |H_0^(3) ∩ δ(v)|` at `v`. -/
def c5_av {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h => match inst.kind h with | .h0_3 => inst.inc h v | _ => false)

/-- Total `H_0^+` edges `h_v = |δ_{H_0^+}(v)|` at `v`. -/
def c5_hv {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h => (inst.kind h).isH0Plus && inst.inc h v)

/-- Total used boundary 3-edges `C_tot = |Q|`. -/
def c5_Ctot {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) : Nat :=
  (List.finRange M).countP (fun h => (inst.kind h).isQEdge)

/-- Total used boundary 3-edges not incident to `v`: `C'_tot(v) = |Q \ Q_v|`. -/
def c5_C'tot {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h => (inst.kind h).isQEdge && !(inst.inc h v))

/-- Total unused boundary 3-edges `|I_0^(3)|`. -/
def c5_I0 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) : Nat :=
  (List.finRange M).countP (fun h => match inst.kind h with | .i0_3 => true | _ => false)

/-- Total unused boundary 2-edges `∑_v b_{0, v}`. -/
def c5_B0tot {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) : Nat :=
  listSum (List.finRange n') inst.b2FreeAt

/-- Total used boundary 2-edges `∑_v b_v^{used}`. -/
def c5_BusedTot {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) : Nat :=
  listSum (List.finRange n') inst.bUsed

/-- Doubled parity penalty `2 η_v = 1[c_v ≥ 1] ∈ {0, 1}`. -/
def c5_eta2 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  if 0 < inst.totalQ v then 1 else 0

/-- Tight vertex in `ChildAtomInstance`: `d_{H_a}(v) = L`. -/
def c5_isTight {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Prop :=
  inst.vertexDeg v = L

/-- Active tight vertex (`V_tight` in `simplified_proof_v1.md`): `d_{H_a}(v) = L` and `b_{0, v} < k - 2`. -/
def c5_isActiveTight {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Prop :=
  inst.vertexDeg v = L ∧ inst.b2FreeAt v < k - 2

/-- `2 * L * M_0(v)` evaluated at vertex `v` of `inst`. -/
def c5_twoL_M0_at {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Int :=
  c5_twoL_M0 k L (c5_eta2 inst v) (inst.bUsed v) (inst.totalQ v) (c5_av inst v) (c5_hv inst v)

/-- `2 * L * M(v)` evaluated at vertex `v` of `inst`. -/
def c5_twoL_M_at {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Int :=
  c5_twoL_M k L (c5_eta2 inst v) (inst.bUsed v) (inst.totalQ v) (c5_av inst v) (c5_hv inst v) (c5_Ctot inst)

/-- `M_0(v)` in `Q` evaluated at vertex `v` of `inst`. -/
def c5_M0_Q_at {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Q :=
  c5_M0_Q k L (c5_eta2 inst v) (inst.bUsed v) (inst.totalQ v) (c5_av inst v) (c5_hv inst v)

/-- `M(v)` in `Q` evaluated at vertex `v` of `inst`. -/
def c5_M_Q_at {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Q :=
  c5_M_Q k L (c5_eta2 inst v) (inst.bUsed v) (inst.totalQ v) (c5_av inst v) (c5_hv inst v) (c5_Ctot inst)

/-- Condition `(W-ok)` in `2 * L`-scaled `Int` form. -/
def c5_Wok_int {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Prop :=
  c5_defStd_twoL k L (c5_Ctot inst) ≤ c5_twoL_M0_at inst v

/-- Condition `(W-ok)` in `Q`: `max(0, (k/L) Ctot - 1) ≤ M_0(v)`. -/
def c5_Wok_Q {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Prop :=
  c5_defStd_Q k L (c5_Ctot inst) ≤ c5_M0_Q_at inst v

/-! ### 4.3 Degree Decomposition, Global Balance `(⋆_0)`, and Tight-Cut-Free `(TC)` -/

theorem c5_eta2_le_one {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') :
    c5_eta2 inst v ≤ 1 := by
  unfold c5_eta2; split <;> omega

theorem c5_av_le_hv {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') :
    c5_av inst v ≤ c5_hv inst v := by
  unfold c5_av c5_hv
  apply countP_le_of_imp
  intro h hh
  cases hk : inst.kind h <;> simp [hk, AtomEdgeKind.isH0Plus] at hh ⊢
  exact hh

theorem c5_c0v_le_hv {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') :
    c5_c0v inst v ≤ c5_hv inst v := by
  unfold c5_c0v c5_hv
  apply countP_le_of_imp
  intro h hh
  cases hk : inst.kind h <;> simp [hk, AtomEdgeKind.isH0Plus] at hh ⊢
  exact hh

theorem c5_cv_add_C'tot {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') :
    inst.totalQ v + c5_C'tot inst v = c5_Ctot inst := by
  unfold ChildAtomInstance.totalQ c5_C'tot c5_Ctot
  rw [← c5_countP_split_disj]
  · apply countP_congr
    intro h _
    cases (inst.kind h).isQEdge <;> cases inst.inc h v <;> rfl
  · intro h _ hh
    have ⟨_, hi⟩ := Bool.and_eq_true_iff.mp hh
    simp [hi]

theorem c5_cv_le_Ctot {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') :
    inst.totalQ v ≤ c5_Ctot inst := by
  have := c5_cv_add_C'tot inst v; omega

theorem c5_inc_card_ge_two {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) :
    2 ≤ setCard (inst.inc h) := by
  have hc := inst.inc_card h
  cases hk : inst.kind h <;> rw [hk] at hc <;> dsimp only at hc <;> omega

theorem c5_exists_other_inc {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (h : Fin M) (v : Fin n') :
    ∃ y : Fin n', y ≠ v ∧ inst.inc h y = true := by
  apply Classical.byContradiction
  intro hno
  have hle : setCard (inst.inc h) ≤ setCard (fun x : Fin n' => x == v) := by
    unfold setCard
    apply countP_le_of_imp
    intro y hy
    by_cases hyv : y = v
    · subst hyv; simp
    · exact False.elim (hno ⟨y, hyv, hy⟩)
  have h1 : setCard (fun x : Fin n' => x == v) = 1 := countP_finRange_beq v
  have h2 := c5_inc_card_ge_two inst h
  omega

theorem c5_atomEdgeCrosses_singleton {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v : Fin n') (h : Fin M) :
    atomEdgeCrosses inst.inc inst.kind (fun x => x == v) h = inst.inc h v := by
  have ⟨y, hyv, hy_inc⟩ := c5_exists_other_inc inst h v
  have hany_v : (List.finRange n').any (fun x => inst.inc h x && (x == v)) = inst.inc h v := by
    cases hi : inst.inc h v
    · cases ha : (List.finRange n').any (fun x => inst.inc h x && (x == v))
      · rfl
      · exfalso
        have ⟨x, _, hx⟩ := List.any_eq_true.mp ha
        have ⟨hix, hxv⟩ := Bool.and_eq_true_iff.mp hx
        rw [beq_iff_eq.mp hxv, hi] at hix; cases hix
    · exact List.any_eq_true.mpr ⟨v, mem_finRange v, Bool.and_eq_true_iff.mpr ⟨hi, by simp⟩⟩
  have hany_other : (List.finRange n').any (fun z => inst.inc h z && !(z == v)) = true :=
    List.any_eq_true.mpr ⟨y, mem_finRange y, Bool.and_eq_true_iff.mpr ⟨hy_inc, by
      cases hEq : (y == v)
      · rfl
      · exact absurd (beq_iff_eq.mp hEq) hyv⟩⟩
  unfold atomEdgeCrosses
  cases inst.kind h <;> simp only [hany_v, hany_other, Bool.and_true]

/-- Exact vertex degree decomposition: `vertexDeg v = bUsed v + b2FreeAt v + totalQ v + h_v`. -/
theorem c5_vertexDeg_eq {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') :
    inst.vertexDeg v = inst.bUsed v + inst.b2FreeAt v + inst.totalQ v + c5_hv inst v := by
  unfold ChildAtomInstance.vertexDeg atomCutSize
  have h1 : (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (fun x => x == v)) =
      (List.finRange M).countP (fun h => inst.inc h v) :=
    countP_congr (List.finRange M) (fun h _ => c5_atomEdgeCrosses_singleton inst v h)
  have h2 : listSum (List.finRange n') (fun x =>
      if (x == v) then inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x) else 0) =
      inst.b2FreeAt v + inst.bUsed v :=
    listSum_finRange_ite_beq v (fun x => inst.b2FreeAt x + inst.bUsed x)
  have h3 : (List.finRange M).countP (fun h => inst.inc h v) = inst.totalQ v + c5_hv inst v := by
    unfold ChildAtomInstance.totalQ c5_hv
    rw [← c5_countP_split_disj]
    · apply countP_congr
      intro h _
      cases inst.kind h <;> cases inst.inc h v <;> rfl
    · intro h _ hh
      have ⟨hq, _⟩ := Bool.and_eq_true_iff.mp hh
      cases hk : inst.kind h <;> simp [hk, AtomEdgeKind.isQEdge, AtomEdgeKind.isH0Plus] at hq ⊢
  rw [h1, h2, h3]
  omega

theorem c5_deg_eq_L_decomp {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n')
    (ht : inst.vertexDeg v = L) :
    inst.bUsed v + inst.b2FreeAt v + inst.totalQ v + c5_hv inst v = L := by
  rw [← c5_vertexDeg_eq inst v]; exact ht

/-- Exact global balance at `t_0`: `BusedTot + B0tot + I0 + Ctot = L`. -/
theorem c5_global_balance_eq {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) :
    c5_BusedTot inst + c5_B0tot inst + c5_I0 inst + c5_Ctot inst = L := by
  have hdeg := inst.deg_t0_eq
  have hsum : listSum (List.finRange n') (fun v =>
      inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) =
      c5_B0tot inst + c5_BusedTot inst :=
    listSum_add inst.b2FreeAt inst.bUsed (List.finRange n')
  have hcnt : ∀ (p : Fin M → Bool),
      (∀ h : Fin M, p h = match inst.kind h with | .i0_3 | .qEdge _ => true | _ => false) →
      (List.finRange M).countP p = c5_I0 inst + c5_Ctot inst := by
    intro p hp
    unfold c5_I0 c5_Ctot
    rw [← c5_countP_split_disj]
    · apply countP_congr
      intro h _
      rw [hp h]
      cases inst.kind h <;> rfl
    · intro h _ hh
      cases hk : inst.kind h <;> simp [hk, AtomEdgeKind.isQEdge] at hh ⊢
  have h1 : ∀ (a : Nat) (p : Fin M → Bool),
      (∀ h : Fin M, p h = match inst.kind h with | .i0_3 | .qEdge _ => true | _ => false) →
      a + (List.finRange M).countP p = L →
      a + (c5_I0 inst + c5_Ctot inst) = L := by
    intro a p hp hEq
    rw [← hcnt p hp]
    exact hEq
  rw [hsum] at hdeg
  have hdeg' := h1 _ _ (fun h => by cases inst.kind h <;> rfl) hdeg
  omega

/-- Global balance `(⋆_0)`: `∑_v b_v^{used} + C_tot + (k - 2) ≤ L`. -/
theorem c5_global_balance_le {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) :
    c5_BusedTot inst + c5_Ctot inst + (k - 2) ≤ L := by
  have heq := c5_global_balance_eq inst
  have hun : k - 2 ≤ c5_B0tot inst + c5_I0 inst := inst.unused_t0_ge
  omega

theorem c5_bUsed_le_BusedTot {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') :
    inst.bUsed v ≤ c5_BusedTot inst :=
  c5_listSum_finRange_single_le inst.bUsed v

theorem c5_bUsed_pair_le_BusedTot {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    {v w : Fin n'} (hne : v ≠ w) :
    inst.bUsed v + inst.bUsed w ≤ c5_BusedTot inst :=
  c5_listSum_finRange_pair_le inst.bUsed hne

theorem c5_bUsed_add_Ctot_le {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') :
    inst.bUsed v + c5_Ctot inst + (k - 2) ≤ L := by
  have h1 := c5_bUsed_le_BusedTot inst v
  have h2 := c5_global_balance_le inst
  omega

theorem c5_bUsed_pair_add_Ctot_le {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    {v w : Fin n'} (hne : v ≠ w) :
    inst.bUsed v + inst.bUsed w + c5_Ctot inst + (k - 2) ≤ L := by
  have h1 := c5_bUsed_pair_le_BusedTot inst hne
  have h2 := c5_global_balance_le inst
  omega

theorem c5_bUsed_pair_add_C'tot_le {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    {w v1 : Fin n'} (hne : w ≠ v1) :
    inst.bUsed w + inst.bUsed v1 + inst.totalQ v1 + c5_C'tot inst v1 + (k - 2) ≤ L := by
  have h1 := c5_bUsed_pair_add_Ctot_le inst hne
  have h2 := c5_cv_add_C'tot inst v1
  omega

theorem c5_bUsed_add_C'tot_le {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v1 : Fin n') :
    inst.bUsed v1 + inst.totalQ v1 + c5_C'tot inst v1 + (k - 2) ≤ L := by
  have h1 := c5_bUsed_add_Ctot_le inst v1
  have h2 := c5_cv_add_C'tot inst v1
  omega

/-- Exact cut-size identity for `S' \ {v}` (equivalently `{t_0, v}`):
    `d_H({t_0, v}) + b_{0, v} + b_v^{used} + c_{0, v} = h_v + L`. -/
theorem c5_atomCutSize_compl_singleton_eq {k L n' M : Nat}
    (inst : ChildAtomInstance k L n' M) (v : Fin n') :
    atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (setCompl (fun x => x == v)) +
      inst.b2FreeAt v + inst.bUsed v + c5_c0v inst v =
      c5_hv inst v + L := by
  have hcr : ∀ h : Fin M,
      atomEdgeCrosses inst.inc inst.kind (setCompl (fun x => x == v)) h =
        match inst.kind h with
        | .h0_3 | .h0_2 => inst.inc h v
        | .i0_3 | .qEdge _ => true := by
    intro h
    have ⟨y, hyv, hy_inc⟩ := c5_exists_other_inc inst h v
    have hany_other : (List.finRange n').any (fun x => inst.inc h x && setCompl (fun z => z == v) x) = true :=
      List.any_eq_true.mpr ⟨y, mem_finRange y, Bool.and_eq_true_iff.mpr ⟨hy_inc, by
        dsimp only [setCompl]
        cases hEq : (y == v)
        · rfl
        · exact absurd (beq_iff_eq.mp hEq) hyv⟩⟩
    have hany_v : (List.finRange n').any (fun x => inst.inc h x && !setCompl (fun z => z == v) x) = inst.inc h v := by
      have hpt : ∀ x : Fin n', (inst.inc h x && !setCompl (fun z => z == v) x) = (inst.inc h x && (x == v)) := by
        intro x; dsimp only [setCompl]; cases (x == v) <;> rfl
      cases hi : inst.inc h v
      · cases ha : (List.finRange n').any (fun x => inst.inc h x && !setCompl (fun z => z == v) x)
        · rfl
        · exfalso
          have ⟨x, _, hx⟩ := List.any_eq_true.mp ha
          rw [hpt x] at hx
          have ⟨hix, hxv⟩ := Bool.and_eq_true_iff.mp hx
          rw [beq_iff_eq.mp hxv, hi] at hix; cases hix
      · refine List.any_eq_true.mpr ⟨v, mem_finRange v, ?_⟩
        rw [hpt v]; exact Bool.and_eq_true_iff.mpr ⟨hi, by simp⟩
    unfold atomEdgeCrosses
    cases inst.kind h <;> simp only [hany_other, hany_v, Bool.true_and]
  unfold atomCutSize
  let pH : Fin M → Bool := fun h => match inst.kind h with | .h0_3 | .h0_2 => inst.inc h v | _ => false
  let pB : Fin M → Bool := fun h => match inst.kind h with | .i0_3 | .qEdge _ => true | _ => false
  have hcnt1 : (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (setCompl (fun x => x == v))) =
      (List.finRange M).countP pH + (List.finRange M).countP pB := by
    rw [← c5_countP_split_disj]
    · apply countP_congr
      intro h _
      rw [hcr h]
      dsimp only [pH, pB]
      cases inst.kind h <;> simp
    · intro h _ hh
      dsimp only [pH, pB] at hh ⊢
      cases hk : inst.kind h <;> simp [hk] at hh ⊢
  have hcnt2 : (List.finRange M).countP pH + c5_c0v inst v = c5_hv inst v := by
    unfold c5_c0v c5_hv
    rw [← c5_countP_split_disj]
    · apply countP_congr
      intro h _
      dsimp only [pH]
      cases inst.kind h <;> simp [AtomEdgeKind.isH0Plus]
    · intro h _ hh
      dsimp only [pH] at hh
      cases hk : inst.kind h <;> simp [hk] at hh ⊢
  have hcntB : (List.finRange M).countP pB = c5_I0 inst + c5_Ctot inst := by
    unfold c5_I0 c5_Ctot
    rw [← c5_countP_split_disj]
    · apply countP_congr
      intro h _
      dsimp only [pB]
      cases inst.kind h <;> rfl
    · intro h _ hh
      cases hk : inst.kind h <;> simp [hk, AtomEdgeKind.isQEdge] at hh ⊢
  have hsum := c5_listSum_finRange_compl_beq v (fun x => inst.b2FreeAt x + inst.bUsed x)
  have hsum_add : listSum (List.finRange n') (fun x => inst.b2FreeAt x + inst.bUsed x) =
      c5_B0tot inst + c5_BusedTot inst :=
    listSum_add inst.b2FreeAt inst.bUsed (List.finRange n')
  have hsum_eq : listSum (List.finRange n') (fun x =>
      if setCompl (fun z => z == v) x then inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x) else 0) =
      listSum (List.finRange n') (fun x => if !(x == v) then inst.b2FreeAt x + inst.bUsed x else 0) :=
    listSum_congr (List.finRange n') (fun _ _ => rfl)
  have hbal := c5_global_balance_eq inst
  rw [hcnt1, hcntB, hsum_eq]
  omega

/-- Tight-cut-free consequence at EVERY vertex `v : Fin n'` (`3 ≤ n'`):
    `1 + b_v^{used} + b_{0, v} + c_{0, v} ≤ h_v` (exact Case B1 parity hypothesis!). -/
theorem c5_vertex_TC_hv {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hn3 : 3 ≤ n') (v : Fin n') :
    1 + inst.bUsed v + inst.b2FreeAt v + c5_c0v inst v ≤ c5_hv inst v := by
  have hcard : setCard (setCompl (fun x : Fin n' => x == v)) = n' - 1 :=
    c5_setCard_compl_singleton v
  have hcut : L + 1 ≤ atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt
      (setCompl (fun x => x == v)) :=
    inst.tight_cut_free (setCompl (fun x => x == v)) (by omega) (by omega)
  have hid := c5_atomCutSize_compl_singleton_eq inst v
  omega

/-- Full `(TC)` at every tight vertex (`3 ≤ n'`, `vertexDeg v = L`):
    `1 + 2 b_v^{used} + 2 b_{0, v} + c_v + c_{0, v} ≤ L`. -/
theorem c5_tight_vertex_TC_full {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hn3 : 3 ≤ n') (v : Fin n') (ht : inst.vertexDeg v = L) :
    1 + 2 * inst.bUsed v + 2 * inst.b2FreeAt v + inst.totalQ v + c5_c0v inst v ≤ L := by
  have hhv := c5_vertex_TC_hv inst hn3 v
  have hdeg := c5_deg_eq_L_decomp inst v ht
  omega

/-- Standard `(TC)` at every tight vertex: `2 b_v^{used} + c_v ≤ L - 1`. -/
theorem c5_tight_vertex_TC {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hn3 : 3 ≤ n') (v : Fin n') (ht : inst.vertexDeg v = L) :
    2 * inst.bUsed v + inst.totalQ v ≤ L - 1 := by
  have h := c5_tight_vertex_TC_full inst hn3 v ht
  omega

/-- Lower bound `L + 1 ≤ 2 h_v + c_v` at every tight vertex (`3 ≤ n'`), used in Branch H Case B1 deficit. -/
theorem c5_tight_vertex_two_hv_ge {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hn3 : 3 ≤ n') (v : Fin n') (ht : inst.vertexDeg v = L) :
    L + 1 ≤ 2 * c5_hv inst v + inst.totalQ v := by
  have hhv := c5_vertex_TC_hv inst hn3 v
  have hdeg := c5_deg_eq_L_decomp inst v ht
  omega

/-- Auto-pass for inactive tight vertices (`k - 2 ≤ b_{0, v}`): ANY valid assignment satisfies `tight_bound` at `v`. -/
theorem c5_autoPass_of_b2FreeAt_ge {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (assign : Fin M → Option (Fin k × Fin n' × Fin n'))
    (hvalid : ∀ h i a b, assign h = some (i, a, b) →
      a ≠ b ∧ inst.inc h a = true ∧ inst.inc h b = true)
    (v : Fin n') (ht : inst.vertexDeg v = L) (hb0 : k - 2 ≤ inst.b2FreeAt v) :
    inst.bUsed v + trimUsedH0 inst assign v + usedQ inst assign v +
      (inst.totalQ v - usedQ inst assign v + 1) / 2 ≤ L - (k - 2) := by
  have hdeg := c5_deg_eq_L_decomp inst v ht
  have htrim : trimUsedH0 inst assign v ≤ c5_hv inst v := by
    unfold trimUsedH0 c5_hv
    apply countP_le_of_imp
    intro h hh
    have ⟨hh0, hm⟩ := Bool.and_eq_true_iff.mp hh
    refine Bool.and_eq_true_iff.mpr ⟨hh0, ?_⟩
    cases ha : assign h with
    | none => rw [ha] at hm; cases hm
    | some p =>
      rcases p with ⟨i, a, b⟩
      rw [ha] at hm
      have ⟨_, hia, hib⟩ := hvalid h i a b ha
      rcases Bool.or_eq_true_iff.mp hm with hav | hbv
      · rw [← beq_iff_eq.mp hav]; exact hia
      · rw [← beq_iff_eq.mp hbv]; exact hib
  have huq : usedQ inst assign v ≤ inst.totalQ v := by
    unfold usedQ ChildAtomInstance.totalQ
    apply countP_le_of_imp
    intro h hh
    exact (Bool.and_eq_true_iff.mp hh).1
  omega

/-! ### 4.4 Step 5.1 Main Structural Theorems on `ChildAtomInstance k L n' M` -/

theorem c5_Wok_Q_iff_int {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hL : 0 < L) (v : Fin n') :
    c5_Wok_Q inst v ↔ c5_Wok_int inst v :=
  c5_defStd_Q_le_M0_iff hL

/-- Step 5.1 Route 1 (`k * C_tot ≤ L`): a failing tight vertex `v_1` is unique, every tight `w ≠ v_1`
    satisfies `(W-ok)` (both `Int` and `Q`), and `21 * L ≤ 25 * (2 b_1 + c_1)` (direct routing to Branch H). -/
theorem step51_route1_unique_and_branchH {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hp : LowerCaseParams k L) (hR1 : k * c5_Ctot inst ≤ L)
    (v1 : Fin n') (ht1 : inst.vertexDeg v1 = L) (hfail : c5_twoL_M0_at inst v1 < 0) :
    (∀ w : Fin n', inst.vertexDeg w = L → w ≠ v1 →
      0 ≤ c5_twoL_M0_at inst w ∧ c5_Wok_int inst w ∧ c5_Wok_Q inst w) ∧
    21 * L ≤ 25 * (2 * inst.bUsed v1 + inst.totalQ v1) := by
  have hd1 := c5_deg_eq_L_decomp inst v1 ht1
  have halpha := c5_route1_alpha_ge_84 hp (c5_eta2_le_one inst v1) (c5_av_le_hv inst v1) hd1 hfail
  refine ⟨?_, halpha⟩
  intro w htw hne
  have hdw := c5_deg_eq_L_decomp inst w htw
  have hbal : inst.bUsed v1 + inst.bUsed w + (k - 2) ≤ L := by
    have := c5_bUsed_pair_add_Ctot_le inst hne.symm; omega
  have hnn : 0 ≤ c5_twoL_M0_at inst w := by
    by_cases hw : c5_twoL_M0_at inst w < 0
    · exact False.elim (c5_route1_pair_impossible hp
        (c5_eta2_le_one inst v1) (c5_av_le_hv inst v1) hd1
        (c5_eta2_le_one inst w) (c5_av_le_hv inst w) hdw
        hbal hfail hw)
    · omega
  have hwok_int : c5_Wok_int inst w := by
    unfold c5_Wok_int c5_defStd_twoL
    simp only [hR1, ↓reduceIte]
    exact hnn
  have hwok_Q : c5_Wok_Q inst w := (c5_Wok_Q_iff_int inst hp.L_pos w).mpr hwok_int
  exact ⟨hnn, hwok_int, hwok_Q⟩

/-- Step 5.1 Route 2 (`L < k * C_tot`): a failing tight vertex `v_1` (`M(v_1) < 0`) is unique,
    every tight `w ≠ v_1` satisfies `0 ≤ M(w)` and `(W-ok)` (both `Int` and `Q`),
    and `(M-low)` holds at `v_1`. -/
theorem step51_route2_unique_and_Mlow {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hp : LowerCaseParams k L) (hR2 : L < k * c5_Ctot inst)
    (v1 : Fin n') (ht1 : inst.vertexDeg v1 = L) (hfail : c5_twoL_M_at inst v1 < 0) :
    (∀ w : Fin n', inst.vertexDeg w = L → w ≠ v1 →
      0 ≤ c5_twoL_M_at inst w ∧ 0 ≤ c5_M_Q_at inst w ∧ c5_Wok_int inst w ∧ c5_Wok_Q inst w) ∧
    (2 * ((L : Int) * (L : Int) - 5 * ((k : Int) * (L : Int)) + (k : Int) * (k : Int)) -
      ((L : Int) - 4 * (k : Int)) * (2 * (inst.bUsed v1 : Int) + (inst.totalQ v1 : Int)) +
      (k : Int) * (inst.totalQ v1 : Int) < 0) := by
  have hd1 := c5_deg_eq_L_decomp inst v1 ht1
  have hbal1 := c5_bUsed_add_Ctot_le inst v1
  have hMlow := c5_route2_M_low hp (c5_eta2_le_one inst v1) (c5_av_le_hv inst v1) hd1 hbal1 hfail
  refine ⟨?_, hMlow⟩
  intro w htw hne
  have hdw := c5_deg_eq_L_decomp inst w htw
  have hbal := c5_bUsed_pair_add_Ctot_le inst hne.symm
  have hsum : 0 < c5_twoL_M_at inst v1 + c5_twoL_M_at inst w :=
    c5_route2_pair_sum_pos hp
      (c5_eta2_le_one inst v1) (c5_av_le_hv inst v1) hd1
      (c5_eta2_le_one inst w) (c5_av_le_hv inst w) hdw hbal
  have hnn : 0 ≤ c5_twoL_M_at inst w := by omega
  have hnnQ : 0 ≤ c5_M_Q_at inst w := (c5_M_Q_nonneg_iff hp.L_pos).mpr hnn
  have hwok_int : c5_Wok_int inst w := by
    unfold c5_Wok_int c5_defStd_twoL
    have hnot : ¬ (k * c5_Ctot inst ≤ L) := by omega
    simp only [hnot, ↓reduceIte]
    unfold c5_twoL_M_at c5_twoL_M at hnn
    unfold c5_twoL_M0_at
    omega
  have hwok_Q : c5_Wok_Q inst w := (c5_Wok_Q_iff_int inst hp.L_pos w).mpr hwok_int
  exact ⟨hnn, hnnQ, hwok_int, hwok_Q⟩

/-- Branch H unified `Q`-margin theorem on `ChildAtomInstance`:
    if `v_1` is tight with `21 * L ≤ 25 * (2 b_1 + c_1)` and `w ≠ v_1` is tight satisfying `(W-ok)`,
    then `w` clears ALL THREE terms in `c5_defH_Q` simultaneously! -/
theorem step52_branchH_margin_Q {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hp : LowerCaseParams k L)
    (v1 w : Fin n') (hne : w ≠ v1) (htw : inst.vertexDeg w = L)
    (halpha : 21 * L ≤ 25 * (2 * inst.bUsed v1 + inst.totalQ v1))
    (hwok : c5_Wok_Q inst w) :
    c5_defH_Q k L (inst.bUsed v1) (inst.totalQ v1) (c5_C'tot inst v1) (c5_Ctot inst) ≤
      c5_M0_Q_at inst w := by
  have hdw := c5_deg_eq_L_decomp inst w htw
  have hbal := c5_bUsed_pair_add_C'tot_le inst hne
  have hdef2 : c5_defH2_Q k L (inst.bUsed v1) (inst.totalQ v1) ≤ c5_M0_Q_at inst w :=
    Q.le_of_lt ((c5_defH2_Q_lt_M0_iff hp.L_pos).mpr
      (c5_branchH_margin_def2 hp (c5_eta2_le_one inst w) (c5_av_le_hv inst w) hdw hbal halpha))
  have hdef3 : c5_defH3_Q k L (inst.bUsed v1) (inst.totalQ v1) (c5_C'tot inst v1) ≤ c5_M0_Q_at inst w :=
    Q.le_of_lt ((c5_defH3_Q_lt_M0_iff hp.L_pos).mpr
      (c5_branchH_margin_def3 hp (c5_eta2_le_one inst w) (c5_av_le_hv inst w) hdw hbal halpha))
  have hdefR2 : c5_defR2_Q k L (c5_Ctot inst) ≤ c5_M0_Q_at inst w :=
    Q.le_trans (Q.le_max_right 0 (c5_defR2_Q k L (c5_Ctot inst))) hwok
  exact Q.max_le hdef2 (Q.max_le hdef3 hdefR2)

/-- Complete Step 5.1 classification outcome on a tight-cut-free `ChildAtomInstance k L n' M`. -/
inductive Step51Outcome {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) : Prop where
  /-- Standard `M^*` already satisfies every active tight vertex `v ∈ V_tight`. -/
  | allPass
      (hpass : ∀ v : Fin n', c5_isActiveTight inst v → c5_Wok_Q inst v)
  /-- Branch H (`α̃ ≥ 0.84`): unique hard vertex `v_1`, `(TC)` auto-pass data, and all 3 `Q`-margins for every tight `w ≠ v_1`. -/
  | branchH
      (v1 : Fin n')
      (hact : c5_isActiveTight inst v1)
      (hTC : 2 * inst.bUsed v1 + inst.totalQ v1 ≤ L - 1)
      (hTC_hv : 1 + inst.bUsed v1 + inst.b2FreeAt v1 + c5_c0v inst v1 ≤ c5_hv inst v1)
      (h2hv : L + 1 ≤ 2 * c5_hv inst v1 + inst.totalQ v1)
      (halpha : 21 * L ≤ 25 * (2 * inst.bUsed v1 + inst.totalQ v1))
      (hwok : ∀ w : Fin n', inst.vertexDeg w = L → w ≠ v1 → c5_Wok_Q inst w)
      (hmarginH : ∀ w : Fin n', inst.vertexDeg w = L → w ≠ v1 →
        c5_defH_Q k L (inst.bUsed v1) (inst.totalQ v1) (c5_C'tot inst v1) (c5_Ctot inst) ≤
          c5_M0_Q_at inst w)
  /-- Branch L (`α̃ < 0.84`, Route 2 only): unique hard vertex `v_1`, `L < k * C_tot`, `M(v_1) < 0`,
      and strict post-drop `Q`-margin at every tight `w ≠ v_1` for all `d ≤ d_ceil`. -/
  | branchL
      (v1 : Fin n')
      (hR2 : L < k * c5_Ctot inst)
      (hact : c5_isActiveTight inst v1)
      (hfail_int : c5_twoL_M_at inst v1 < 0)
      (hfail_Q : c5_M_Q_at inst v1 < 0)
      (halpha : 25 * (2 * inst.bUsed v1 + inst.totalQ v1) < 21 * L)
      (hwok : ∀ w : Fin n', inst.vertexDeg w = L → w ≠ v1 → c5_Wok_Q inst w)
      (hmarginL : ∀ w : Fin n', inst.vertexDeg w = L → w ≠ v1 →
        ∀ d : Nat, d ≤ c5_branchL_dCeil k (c5_twoL_M_at inst v1) →
          c5_defL_Q k L d (c5_Ctot inst) < c5_M0_Q_at inst w)

/-- Master Step 5.1 trichotomy theorem on `ChildAtomInstance k L n' M` (`3 ≤ n'`, `LowerCaseParams k L`). -/
theorem step51_trichotomy {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hp : LowerCaseParams k L) (hn3 : 3 ≤ n') :
    Step51Outcome inst := by
  by_cases hall : ∀ v : Fin n', c5_isActiveTight inst v → c5_Wok_Q inst v
  · exact Step51Outcome.allPass hall
  · have hex : ∃ v1 : Fin n', c5_isActiveTight inst v1 ∧ ¬ c5_Wok_Q inst v1 := by
      apply Classical.byContradiction
      intro hno
      apply hall
      intro v hv
      apply Classical.byContradiction
      intro hnot
      exact hno ⟨v, hv, hnot⟩
    have ⟨v1, hact, hnotQ⟩ := hex
    have hnotInt : ¬ c5_Wok_int inst v1 := fun h => hnotQ ((c5_Wok_Q_iff_int inst hp.L_pos v1).mpr h)
    by_cases hR1 : k * c5_Ctot inst ≤ L
    · -- Route 1: always enters Branch H!
      have hfail : c5_twoL_M0_at inst v1 < 0 := by
        unfold c5_Wok_int c5_defStd_twoL at hnotInt
        simp only [hR1, ↓reduceIte] at hnotInt
        omega
      have ⟨hw_all, halpha⟩ := step51_route1_unique_and_branchH inst hp hR1 v1 hact.1 hfail
      refine Step51Outcome.branchH v1 hact
        (c5_tight_vertex_TC inst hn3 v1 hact.1)
        (c5_vertex_TC_hv inst hn3 v1)
        (c5_tight_vertex_two_hv_ge inst hn3 v1 hact.1)
        halpha
        (fun w htw hne => (hw_all w htw hne).2.2)
        (fun w htw hne => step52_branchH_margin_Q inst hp v1 w hne htw halpha (hw_all w htw hne).2.2)
    · -- Route 2: split solely on `21 * L ≤ 25 * (2 b_1 + c_1)`!
      have hR2 : L < k * c5_Ctot inst := by omega
      have hfail_int : c5_twoL_M_at inst v1 < 0 := by
        unfold c5_Wok_int c5_defStd_twoL at hnotInt
        simp only [hR1, ↓reduceIte] at hnotInt
        unfold c5_twoL_M_at c5_twoL_M
        unfold c5_twoL_M0_at at hnotInt
        omega
      have hfail_Q : c5_M_Q_at inst v1 < 0 := (c5_M_Q_neg_iff hp.L_pos).mpr hfail_int
      have ⟨hw_all, _⟩ := step51_route2_unique_and_Mlow inst hp hR2 v1 hact.1 hfail_int
      by_cases halpha : 21 * L ≤ 25 * (2 * inst.bUsed v1 + inst.totalQ v1)
      · refine Step51Outcome.branchH v1 hact
          (c5_tight_vertex_TC inst hn3 v1 hact.1)
          (c5_vertex_TC_hv inst hn3 v1)
          (c5_tight_vertex_two_hv_ge inst hn3 v1 hact.1)
          halpha
          (fun w htw hne => (hw_all w htw hne).2.2.2)
          (fun w htw hne => step52_branchH_margin_Q inst hp v1 w hne htw halpha (hw_all w htw hne).2.2.2)
      · have halpha_lt : 25 * (2 * inst.bUsed v1 + inst.totalQ v1) < 21 * L := by omega
        refine Step51Outcome.branchL v1 hR2 hact hfail_int hfail_Q halpha_lt
          (fun w htw hne => (hw_all w htw hne).2.2.2) ?_
        intro w htw hne d hd
        have hd_ub := c5_branchL_d_le_dCeil_ub hp.k_pos hfail_int hd
        have hdw := c5_deg_eq_L_decomp inst w htw
        have hd1 := c5_deg_eq_L_decomp inst v1 hact.1
        have hbal := c5_bUsed_pair_add_Ctot_le inst hne
        have hpos := c5_branchL_w_margin hp
          (c5_eta2_le_one inst w) (c5_av_le_hv inst w) hdw
          (c5_eta2_le_one inst v1) (c5_av_le_hv inst v1) hd1
          hbal halpha_lt hd_ub
        exact (c5_defL_Q_lt_M0_iff hp.L_pos).mpr hpos

/-! ### 4.5 Ready-to-Use `ChildAtomInstance` Branch L State 2 & State 3 Wrappers (in `Q`) -/

/-- Branch L State 2 (`d = d_ceil`): vertex `v_1` has nonnegative post-drop margin in `Q`. -/
theorem step53_branchL_state2_v1_ok_Q {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hp : LowerCaseParams k L) (v1 : Fin n') (hfail : c5_twoL_M_at inst v1 < 0)
    (d : Nat) (hd_eq : d = c5_branchL_dCeil k (c5_twoL_M_at inst v1)) :
    0 ≤ c5_M_Q_at inst v1 + (Q.ofNat k / Q.ofNat L) * Q.ofNat d := by
  unfold c5_M_Q_at
  rw [q_le_iff_mul_le_mul_left (q_twoL_pos hp.L_pos), Q.mul_zero, Q.left_distrib,
      c5_twoL_mul_M_Q hp.L_pos, ← Q.mul_assoc, q_twoL_mul_div_L hp.L_pos]
  have hkd : Q.ofNat 2 * Q.ofNat k * Q.ofNat d = qOfInt (2 * (k : Int) * (d : Int)) := by
    simp only [qOfInt_mul, qOfInt_ofNat, qOfInt_two]
  rw [hkd, ← qOfInt_add, qOfInt_nonneg_iff]
  subst hd_eq
  exact c5_branchL_state2_margin (c5_branchL_dCeil_lb hp.k_pos hfail)

/-- Branch L State 3 (`|R| ≤ k`): vertex `v_1` has strictly positive `M_new` in `Q`. -/
theorem step53_branchL_state3_R_le_k_ok_Q {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hp : LowerCaseParams k L) (v1 : Fin n') (ht1 : inst.vertexDeg v1 = L)
    (halpha : 25 * (2 * inst.bUsed v1 + inst.totalQ v1) < 21 * L)
    (d R_card : Nat) (hd_h1 : d ≤ c5_hv inst v1) (hR : R_card ≤ k) :
    0 < c5_Mnew_Q k L (c5_eta2 inst v1) (inst.bUsed v1) (inst.totalQ v1)
          (c5_hv inst v1) d R_card (c5_Ctot inst) := by
  rw [c5_Mnew_Q_pos_iff hp.L_pos hd_h1]
  exact c5_branchL_state3_R_le_k_margin hp (c5_eta2_le_one inst v1)
    (c5_deg_eq_L_decomp inst v1 ht1) (c5_bUsed_add_Ctot_le inst v1) hR halpha

/-- Branch L State 3 (`q = 3`, 2-part `R`): vertex `v_1` has strictly positive `M_new` in `Q`. -/
theorem step53_branchL_state3_q3_2part_ok_Q {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hp : LowerCaseParams k L) (v1 : Fin n') (ht1 : inst.vertexDeg v1 = L)
    (hfail : c5_twoL_M_at inst v1 < 0)
    (halpha : 25 * (2 * inst.bUsed v1 + inst.totalQ v1) < 21 * L)
    (d e2 R_card : Nat) (hd_h1 : d ≤ c5_hv inst v1) (hd : d ≤ k - 3)
    (hR : R_card ≤ e2) (hE2 : e2 + (L - 3 * k) * 2 ≤ 2 * d + c5_Ctot inst) :
    0 < c5_Mnew_Q k L (c5_eta2 inst v1) (inst.bUsed v1) (inst.totalQ v1)
          (c5_hv inst v1) d R_card (c5_Ctot inst) := by
  rw [c5_Mnew_Q_pos_iff hp.L_pos hd_h1]
  exact c5_branchL_state3_q3_2part_margin hp hd (c5_eta2_le_one inst v1) (c5_av_le_hv inst v1)
    (c5_deg_eq_L_decomp inst v1 ht1) (c5_bUsed_add_Ctot_le inst v1) hfail halpha hR hE2

end Kriesell
