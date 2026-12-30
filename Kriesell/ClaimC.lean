/-
  Kriesell/ClaimC.lean  (Draft: work/WS4_ClaimC_Proto.lean)
  Unconditional Replacement Section 5 (`reference/simplified_proof_v1.md`) for Claim C (`LowerCase`):
  1. Pure-`Nat` exact arithmetic cores for Branch L (Step 5.3) under
     `26 ≤ k`, `L % 2 = 1`, `124 * k ≤ 25 * L`, `L < 5 * k`.
  2. Exact drop-weight identities on `ChildAtomInstance` (`drop_z_weight_mono_ne`,
     `drop_z_weight_exact_v1`, `drop_z_weight_state3_ub`, `(E2)` bound `drop_e2_bound_of_Bmax`,
     and `q = 3` two-part containment `card_R_le_e2_of_no_threePart`).
  3. Complete Step 5.3 (`child_atom_branchL`: greedy max-`D` smart drop-`v1`, States 1–3,
     `q ≥ 5`, `q = 4`, `|R| ≤ k`, `q = 3` two-part `R`).
  4. Concrete end-to-end wiring of Step 5.1 (`Kriesell.ClaimCStep51.step51_trichotomy`),
     Step 5.2 Branch H (`Kriesell.ClaimCBranchH.child_atom_branchH`), and
     Lemma 5.1 (`Kriesell.ClaimCBranchH.smartDropColoop_of_childAtom`), yielding unconditional:
     - `child_atom_solver_lower`
     - `lowerCase : Kriesell.LowerCase`
     - `claimC : KriesellPilot.ClaimC_Stmt := C_of_B_and_lower claimB lowerCase`.

  Pure Lean 4.37.0 core (`Init` only): ZERO Mathlib, ZERO external dependencies,
  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`.
-/

import Kriesell.Thresholds
import Kriesell.ClaimB
import Kriesell.ClaimCStep51
import Kriesell.ClaimCBranchH

namespace Kriesell

open KriesellPilot

/-! ## 1. Exact Scaled Integer Margin Parameters & Pure-`Nat` Arithmetic Cores -/

/-- Exact LP target `T_LP(v) = 2 * B_v^LP = 2 * (L - k - bUsed v) - cv v - 1[cv v > 0]`. -/
def childTLP {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  2 * (L - k - inst.bUsed v) - cv inst v - (if 0 < cv inst v then 1 else 0)

/-- Exact scaled standard weight `2 * L * L_v(z)` on `D = ∅`. -/
def stdWeightSum0 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v0 v : Fin n') : Nat :=
  sumFin M (fun h => childEdgeWeight inst v0 setEmpty h v * stdWeightNum inst setEmpty h)

/-- Exact scaled weight `2 * L * L_v(z̃)` after dropping `D` at `v1`. -/
def dropWeightSum {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (v : Fin n') : Nat :=
  sumFin M (fun h => childEdgeWeight inst v1 D h v * stdWeightNum inst D h)

/-- Exact scaled Route-2 margin violation `2 * L * (-M(v1))` at `v1`. -/
def negM2L {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v1 : Fin n') : Nat :=
  (stdWeightSum0 inst v1 v1 + 2 * (k * Ctot inst - L)) - L * childTLP inst v1

/-- Exact ceiling `⌈(L / k) * (-M(v1))⌉ = ⌈negM2L / (2k)⌉`. -/
def branchLDNeed {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v1 : Fin n') : Nat :=
  (negM2L inst v1 + 2 * k - 1) / (2 * k)

/-- Greedy drop cap `d_cap = min(k - 2 - b0 v1, ⌈negM2L / (2k)⌉)`. -/
def branchLDCap {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v1 : Fin n') : Nat :=
  natMin (k - 2 - b0 inst v1) (branchLDNeed inst v1)

/-- Elementary `Nat` helper: `a * ((x + a - 1) / a) ≥ x` and `≤ x + a - 1` for `0 < a`. -/
private theorem mul_ceilDiv_bounds {a x : Nat} (ha : 0 < a) :
    x ≤ a * ((x + a - 1) / a) ∧ a * ((x + a - 1) / a) ≤ x + a - 1 := by
  have hmod := Nat.div_add_mod (x + a - 1) a
  have hlt := Nat.mod_lt (x + a - 1) ha
  omega

/-- Pure-`Nat` arithmetic core for Branch L, every `w ∈ V_tight \ {v1}` across ALL states. -/
theorem branchL_other_vertex_core (k L bw cw b1 c1 C etaw eta1 : Nat)
    (hk : 26 ≤ k) (hL_lo : 124 * k ≤ 25 * L) (hL_hi : L < 5 * k)
    (hetaw : etaw ≤ 1) (heta1 : eta1 ≤ 1)
    (_hbal : bw + b1 + C ≤ L - k + 2) (halpha : 50 * b1 ≤ 21 * L) :
    30 * (k * L) + 16 * k + L * (2 * bw + cw) + 2 * (L * (2 * b1 + c1)) +
      L * etaw + 2 * (L * eta1) ≤
    6 * (L * L) + 6 * L + 2 + 6 * (k * k) +
      12 * (k * bw) + 5 * (k * cw) + 18 * (k * b1) + 10 * (k * c1) := by
  have hL_4k : 4 * k ≤ L := by omega
  have h18_4L : 18 * k ≤ 4 * L := by omega
  -- Drop `bw`, `cw`, `c1`, and `eta` terms cleanly using `L < 5 * k`
  have hbw_drop : 2 * (L * bw) ≤ 12 * (k * bw) := by
    have := Nat.mul_le_mul_right bw (by omega : L ≤ 6 * k)
    rw [Nat.mul_assoc] at this
    omega
  have hcw_drop : L * cw ≤ 5 * (k * cw) := by
    have := Nat.mul_le_mul_right cw (by omega : L ≤ 5 * k)
    rwa [Nat.mul_assoc] at this
  have hc1_drop : 2 * (L * c1) ≤ 10 * (k * c1) := by
    have := Nat.mul_le_mul_right c1 (by omega : L ≤ 5 * k)
    rw [Nat.mul_assoc] at this
    omega
  have hetaw_le : L * etaw ≤ L := by
    have := Nat.mul_le_mul_left L hetaw; rwa [Nat.mul_one] at this
  have heta1_le : L * eta1 ≤ L := by
    have := Nat.mul_le_mul_left L heta1; rwa [Nat.mul_one] at this
  have hLbw : L * (2 * bw + cw) = 2 * (L * bw) + L * cw := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2, Nat.mul_assoc]
  have hLb1 : 2 * (L * (2 * b1 + c1)) = 4 * (L * b1) + 2 * (L * c1) := by
    rw [Nat.mul_add, ← Nat.mul_assoc L 2 b1, Nat.mul_comm L 2, Nat.mul_assoc 2 L b1,
        Nat.mul_add, ← Nat.mul_assoc 2 2 (L * b1)]
  -- Bound `50 * ((4 * L - 18 * k) * b1) ≤ 84 * (L * L) - 378 * (k * L)`
  have hb1_split : (4 * L - 18 * k) * b1 + 18 * (k * b1) = 4 * (L * b1) := by
    have h1 : (4 * L - 18 * k) + 18 * k = 4 * L := by omega
    calc (4 * L - 18 * k) * b1 + 18 * (k * b1)
        = (4 * L - 18 * k) * b1 + (18 * k) * b1 := by rw [Nat.mul_assoc]
      _ = ((4 * L - 18 * k) + 18 * k) * b1 := (Nat.add_mul _ _ _).symm
      _ = (4 * L) * b1 := by rw [h1]
      _ = 4 * (L * b1) := Nat.mul_assoc 4 L b1
  have hb1_50 : 50 * ((4 * L - 18 * k) * b1) + 378 * (k * L) ≤ 84 * (L * L) := by
    have hmul : (4 * L - 18 * k) * (50 * b1) ≤ (4 * L - 18 * k) * (21 * L) :=
      Nat.mul_le_mul_left (4 * L - 18 * k) halpha
    have hl : (4 * L - 18 * k) * (50 * b1) = 50 * ((4 * L - 18 * k) * b1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (4 * L - 18 * k) 50, Nat.mul_assoc]
    have hr : (4 * L - 18 * k) * (21 * L) + 378 * (k * L) = 84 * (L * L) := by
      have h1 : (4 * L - 18 * k) + 18 * k = 4 * L := by omega
      calc (4 * L - 18 * k) * (21 * L) + 378 * (k * L)
          = (4 * L - 18 * k) * (21 * L) + (18 * k) * (21 * L) := by
              congr 1; rw [Nat.mul_assoc 18 k (21 * L), ← Nat.mul_assoc k 21 L,
                Nat.mul_comm k 21, Nat.mul_assoc 21 k L, ← Nat.mul_assoc 18 21 (k * L)]
        _ = ((4 * L - 18 * k) + 18 * k) * (21 * L) := (Nat.add_mul _ _ _).symm
        _ = (4 * L) * (21 * L) := by rw [h1]
        _ = 84 * (L * L) := by
              rw [Nat.mul_assoc 4 L (21 * L), ← Nat.mul_assoc L 21 L, Nat.mul_comm L 21,
                  Nat.mul_assoc 21 L L, ← Nat.mul_assoc 4 21 (L * L)]
    rw [hl] at hmul; omega
  -- Core quadratic: `1122 * (k * L) + 800 * k ≤ 216 * (L * L) + 300 * (k * k)`
  have hquad : 1122 * (k * L) + 800 * k ≤ 216 * (L * L) + 300 * (k * k) := by
    have hLL : 669600 * (k * L) ≤ 135000 * (L * L) := by
      have h1 := Nat.mul_le_mul_right (25 * L) hL_lo
      have h2 := Nat.mul_le_mul_left 216 h1
      have hl : 216 * (124 * k * (25 * L)) = 669600 * (k * L) := by
        rw [Nat.mul_assoc 124 k (25 * L), ← Nat.mul_assoc k 25 L, Nat.mul_comm k 25,
            Nat.mul_assoc 25 k L, ← Nat.mul_assoc 124 25 (k * L), ← Nat.mul_assoc 216 (124 * 25) (k * L)]
      have hr : 216 * (25 * L * (25 * L)) = 135000 * (L * L) := by
        rw [Nat.mul_assoc 25 L (25 * L), ← Nat.mul_assoc L 25 L, Nat.mul_comm L 25,
            Nat.mul_assoc 25 L L, ← Nat.mul_assoc 25 25 (L * L), ← Nat.mul_assoc 216 (25 * 25) (L * L)]
      rw [hl, hr] at h2; exact h2
    have hkL_ub : 31650 * (k * L) ≤ 158250 * (k * k) := by
      have h1 := Nat.mul_le_mul_left k (by omega : L ≤ 5 * k)
      have h2 := Nat.mul_le_mul_left 31650 h1
      have hr : 31650 * (k * (5 * k)) = 158250 * (k * k) := by
        rw [← Nat.mul_assoc k 5 k, Nat.mul_comm k 5, Nat.mul_assoc 5 k k, ← Nat.mul_assoc 31650 5 (k * k)]
      rw [hr] at h2; exact h2
    have hkk : 26 * k ≤ k * k := by
      have := Nat.mul_le_mul_right k hk; exact this
    omega
  rw [hLbw, hLb1]
  omega

/-- Pure-`Nat` contradiction for Branch L State 3, `q ≥ 5`. -/
theorem branchL_state3_q_ge5_contra (k L q d C e2 : Nat)
    (hk : 26 ≤ k) (hL_lo : 124 * k ≤ 25 * L) (hq : 5 ≤ q)
    (hd : d ≤ k - 3) (hC : C ≤ L - k + 2)
    (hE2 : e2 + (q - 1) * L ≤ 3 * (k * (q - 1)) + 2 * d + C) : False := by
  have h1 : (q - 2) * L + L = (q - 1) * L := by
    calc (q - 2) * L + L = (q - 2) * L + 1 * L := by rw [Nat.one_mul]
      _ = ((q - 2) + 1) * L := (Nat.add_mul _ _ _).symm
      _ = (q - 1) * L := by congr 1; omega
  have h25L : 124 * (k * (q - 2)) ≤ 25 * ((q - 2) * L) := by
    have h := Nat.mul_le_mul_left (q - 2) hL_lo
    have hl : (q - 2) * (124 * k) = 124 * (k * (q - 2)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q - 2) 124, Nat.mul_assoc, Nat.mul_comm (q - 2) k]
    have hr : (q - 2) * (25 * L) = 25 * ((q - 2) * L) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q - 2) 25, Nat.mul_assoc]
    rw [hl, hr] at h; exact h
  have hq_split : k * (q - 1) = k * (q - 2) + k := by
    calc k * (q - 1) = k * ((q - 2) + 1) := by congr 1; omega
      _ = k * (q - 2) + k * 1 := Nat.mul_add _ _ _
      _ = k * (q - 2) + k := by rw [Nat.mul_one]
  have hkq2 : 3 * k ≤ k * (q - 2) := by
    have := Nat.mul_le_mul_left k (by omega : 3 ≤ q - 2); rwa [Nat.mul_comm k 3] at this
  omega

/-- Pure-`Nat` contradiction for Branch L State 3, `q = 4`. -/
theorem branchL_state3_q4_contra (k L b1 c1 eta1 d C e2 : Nat)
    (hk : 26 ≤ k) (hL_lo : 124 * k ≤ 25 * L) (hL_hi : L < 5 * k)
    (heta1 : eta1 ≤ 1) (hd : d ≤ k - 3) (hC : b1 + C ≤ L - k + 2)
    (hE2 : e2 + 3 * L ≤ 9 * k + 2 * d + C)
    (hM_neg : 2 * (L * L) + 2 * L + 2 * (k * k) + 8 * (k * b1) + 5 * (k * c1) <
      10 * (k * L) + 4 * k + L * (2 * b1 + c1) + L * eta1) : False := by
  have hb1_small : 25 * b1 + 100 ≤ 2 * k := by omega
  have hLb1 : 25 * (2 * (L * b1)) ≤ 4 * (k * L) := by
    have h1 := Nat.mul_le_mul_left (2 * L) (by omega : 25 * b1 ≤ 2 * k)
    have hl : 2 * L * (25 * b1) = 25 * (2 * (L * b1)) := by
      rw [Nat.mul_assoc 2 L (25 * b1), ← Nat.mul_assoc L 25 b1, Nat.mul_comm L 25,
          Nat.mul_assoc 25 L b1, ← Nat.mul_assoc 2 25 (L * b1), Nat.mul_comm 2 25, Nat.mul_assoc 25 2 (L * b1)]
    have hr : 2 * L * (2 * k) = 4 * (k * L) := by
      rw [Nat.mul_assoc 2 L (2 * k), ← Nat.mul_assoc L 2 k, Nat.mul_comm L 2,
          Nat.mul_assoc 2 L k, ← Nat.mul_assoc 2 2 (L * k), Nat.mul_comm L k]
    rw [hl, hr] at h1; exact h1
  have hLsplit : L * (2 * b1 + c1) = 2 * (L * b1) + L * c1 := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2, Nat.mul_assoc]
  have hc1_drop : L * c1 ≤ 5 * (k * c1) := by
    have := Nat.mul_le_mul_right c1 (by omega : L ≤ 5 * k); rwa [Nat.mul_assoc] at this
  have heta_le : L * eta1 ≤ L := by
    have := Nat.mul_le_mul_left L heta1; rwa [Nat.mul_one] at this
  have hLL : 6200 * (k * L) ≤ 1250 * (L * L) := by
    have h1 := Nat.mul_le_mul_right L hL_lo
    have h2 := Nat.mul_le_mul_left 50 h1
    have hl : 50 * (124 * k * L) = 6200 * (k * L) := by
      rw [Nat.mul_assoc 124 k L, ← Nat.mul_assoc 50 124 (k * L)]
    have hr : 50 * (25 * L * L) = 1250 * (L * L) := by
      rw [Nat.mul_assoc 25 L L, ← Nat.mul_assoc 50 25 (L * L)]
    rw [hl, hr] at h2; exact h2
  have hkL_ub : 150 * (k * L) ≤ 750 * (k * k) := by
    have h1 := Nat.mul_le_mul_left k (by omega : L ≤ 5 * k)
    have h2 := Nat.mul_le_mul_left 150 h1
    have hr : 150 * (k * (5 * k)) = 750 * (k * k) := by
      rw [← Nat.mul_assoc k 5 k, Nat.mul_comm k 5, Nat.mul_assoc 5 k k, ← Nat.mul_assoc 150 5 (k * k)]
    rw [hr] at h2; exact h2
  rw [hLsplit] at hM_neg
  omega

/-- Pure-`Nat` arithmetic core for Branch L State 3 when `|R| ≤ k`. -/
theorem branchL_state3_R_le_k_core (k L b1 c1 eta1 R C : Nat)
    (hk : 26 ≤ k) (hL_lo : 124 * k ≤ 25 * L) (heta1 : eta1 ≤ 1)
    (hR : R ≤ k) (hC : b1 + C ≤ L - k + 2) (halpha : 25 * (2 * b1 + c1) ≤ 21 * L) :
    6 * (k * L) + L * (2 * b1 + c1) + L * eta1 + 2 * (k * R) + 2 * (k * C) ≤
    2 * (L * L) + 2 * L + 4 * (k * b1) + 3 * (k * c1) := by
  have hRC : R + C + b1 ≤ L + 2 := by omega
  have h2kRC : 2 * (k * R) + 2 * (k * C) + 2 * (k * b1) ≤ 2 * (k * L) + 4 * k := by
    have h1 := Nat.mul_le_mul_left (2 * k) hRC
    have hl : 2 * k * (R + C + b1) = 2 * (k * R) + 2 * (k * C) + 2 * (k * b1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc 2 k R, Nat.mul_assoc 2 k C, Nat.mul_assoc 2 k b1]
    have hr : 2 * k * (L + 2) = 2 * (k * L) + 4 * k := by
      rw [Nat.mul_add, Nat.mul_assoc 2 k L]; omega
    rw [hl, hr] at h1; exact h1
  have hLsub3 : (L - 3 * k) + 3 * k = L := by omega
  have h3k_split : (L - 3 * k) * (2 * b1 + c1) + 6 * (k * b1) + 3 * (k * c1) = L * (2 * b1 + c1) := by
    have h1 : 3 * k * (2 * b1 + c1) = 6 * (k * b1) + 3 * (k * c1) := by
      rw [Nat.mul_add, Nat.mul_assoc 3 k (2 * b1), ← Nat.mul_assoc k 2 b1, Nat.mul_comm k 2,
          Nat.mul_assoc 2 k b1, ← Nat.mul_assoc 3 2 (k * b1), Nat.mul_assoc 3 k c1]
    rw [Nat.add_assoc, ← h1, ← Nat.add_mul, hLsub3]
  have h25_alpha : 25 * ((L - 3 * k) * (2 * b1 + c1)) + 63 * (k * L) ≤ 21 * (L * L) := by
    have h1 := Nat.mul_le_mul_left (L - 3 * k) halpha
    have hl : (L - 3 * k) * (25 * (2 * b1 + c1)) = 25 * ((L - 3 * k) * (2 * b1 + c1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (L - 3 * k) 25, Nat.mul_assoc]
    have hr : (L - 3 * k) * (21 * L) + 63 * (k * L) = 21 * (L * L) := by
      calc (L - 3 * k) * (21 * L) + 63 * (k * L)
          = (L - 3 * k) * (21 * L) + (3 * k) * (21 * L) := by
              congr 1; rw [Nat.mul_assoc 3 k (21 * L), ← Nat.mul_assoc k 21 L,
                Nat.mul_comm k 21, Nat.mul_assoc 21 k L, ← Nat.mul_assoc 3 21 (k * L)]
        _ = ((L - 3 * k) + 3 * k) * (21 * L) := (Nat.add_mul _ _ _).symm
        _ = L * (21 * L) := by rw [hLsub3]
        _ = 21 * (L * L) := by rw [← Nat.mul_assoc, Nat.mul_comm L 21, Nat.mul_assoc]
    rw [hl] at h1; omega
  have hLL : 3596 * (k * L) ≤ 725 * (L * L) := by
    have h1 := Nat.mul_le_mul_right L hL_lo
    have h2 := Nat.mul_le_mul_left 29 h1
    have hl : 29 * (124 * k * L) = 3596 * (k * L) := by
      rw [Nat.mul_assoc 124 k L, ← Nat.mul_assoc 29 124 (k * L)]
    have hr : 29 * (25 * L * L) = 725 * (L * L) := by
      rw [Nat.mul_assoc 25 L L, ← Nat.mul_assoc 29 25 (L * L)]
    rw [hl, hr] at h2; exact h2
  have heta_le : L * eta1 ≤ L := by
    have := Nat.mul_le_mul_left L heta1; rwa [Nat.mul_one] at this
  omega

/-- Pure-`Nat` arithmetic core for Branch L State 3, `q = 3` with `|R| ≤ e2`. -/
theorem branchL_state3_q3_twoPart_core (k L b1 c1 eta1 d R C : Nat)
    (hk : 26 ≤ k) (hL_lo : 124 * k ≤ 25 * L) (hL_hi : L < 5 * k) (heta1 : eta1 ≤ 1)
    (hd : d ≤ k - 3) (hC : b1 + C ≤ L - k + 2)
    (hR_e2 : R + 2 * L ≤ 6 * k + 2 * d + C)
    (halpha : 25 * (2 * b1 + c1) ≤ 21 * L)
    (hM_neg : 2 * (L * L) + 2 * L + 2 * (k * k) + 8 * (k * b1) + 5 * (k * c1) <
      10 * (k * L) + 4 * k + L * (2 * b1 + c1) + L * eta1) :
    6 * (k * L) + L * (2 * b1 + c1) + L * eta1 + 2 * (k * R) + 2 * (k * C) ≤
    2 * (L * L) + 2 * L + 4 * (k * b1) + 3 * (k * c1) := by
  have hRC_ub : R + C + 2 * b1 + 2 ≤ 6 * k := by omega
  have h2kRC : 2 * (k * R) + 2 * (k * C) + 4 * (k * b1) + 4 * k ≤ 12 * (k * k) := by
    have h1 := Nat.mul_le_mul_left (2 * k) hRC_ub
    have hl : 2 * k * (R + C + 2 * b1 + 2) =
        2 * (k * R) + 2 * (k * C) + 4 * (k * b1) + 4 * k := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_assoc 2 k R, Nat.mul_assoc 2 k C,
          Nat.mul_assoc 2 k (2 * b1), ← Nat.mul_assoc k 2 b1, Nat.mul_comm k 2,
          Nat.mul_assoc 2 k b1, ← Nat.mul_assoc 2 2 (k * b1)]
      omega
    have hr : 2 * k * (6 * k) = 12 * (k * k) := by
      rw [Nat.mul_assoc 2 k (6 * k), ← Nat.mul_assoc k 6 k, Nat.mul_comm k 6,
          Nat.mul_assoc 6 k k, ← Nat.mul_assoc 2 6 (k * k)]
    rw [hl, hr] at h1; exact h1
  -- Extract lower bound `2 * (k * b1)` from `hM_neg` (since `L * c1 ≤ 5 * (k * c1)` and `2 * L - 8 * k ≤ 2 * k`)
  have hLsplit : L * (2 * b1 + c1) = 2 * (L * b1) + L * c1 := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2, Nat.mul_assoc]
  have hc1_drop : L * c1 ≤ 5 * (k * c1) := by
    have := Nat.mul_le_mul_right c1 (by omega : L ≤ 5 * k); rwa [Nat.mul_assoc] at this
  have hLb1_ub : 2 * (L * b1) ≤ 10 * (k * b1) := by
    have := Nat.mul_le_mul_right b1 (by omega : L ≤ 5 * k)
    rw [Nat.mul_assoc] at this; omega
  have heta_le : L * eta1 ≤ L := by
    have := Nat.mul_le_mul_left L heta1; rwa [Nat.mul_one] at this
  have h2kb1_lb : 2 * (L * L) + 2 * (k * k) + L ≤ 10 * (k * L) + 4 * k + 2 * (k * b1) := by
    rw [hLsplit] at hM_neg; omega
  -- Split `L * (2 * b1 + c1) = (L - 3 * k) * (2 * b1 + c1) + 6 * (k * b1) + 3 * (k * c1)`
  have hLsub3 : (L - 3 * k) + 3 * k = L := by omega
  have h3k_split : (L - 3 * k) * (2 * b1 + c1) + 6 * (k * b1) + 3 * (k * c1) = L * (2 * b1 + c1) := by
    have h1 : 3 * k * (2 * b1 + c1) = 6 * (k * b1) + 3 * (k * c1) := by
      rw [Nat.mul_add, Nat.mul_assoc 3 k (2 * b1), ← Nat.mul_assoc k 2 b1, Nat.mul_comm k 2,
          Nat.mul_assoc 2 k b1, ← Nat.mul_assoc 3 2 (k * b1), Nat.mul_assoc 3 k c1]
    rw [Nat.add_assoc, ← h1, ← Nat.add_mul, hLsub3]
  have h25_alpha : 25 * ((L - 3 * k) * (2 * b1 + c1)) + 63 * (k * L) ≤ 21 * (L * L) := by
    have h1 := Nat.mul_le_mul_left (L - 3 * k) halpha
    have hl : (L - 3 * k) * (25 * (2 * b1 + c1)) = 25 * ((L - 3 * k) * (2 * b1 + c1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (L - 3 * k) 25, Nat.mul_assoc]
    have hr : (L - 3 * k) * (21 * L) + 63 * (k * L) = 21 * (L * L) := by
      calc (L - 3 * k) * (21 * L) + 63 * (k * L)
          = (L - 3 * k) * (21 * L) + (3 * k) * (21 * L) := by
              congr 1; rw [Nat.mul_assoc 3 k (21 * L), ← Nat.mul_assoc k 21 L,
                Nat.mul_comm k 21, Nat.mul_assoc 21 k L, ← Nat.mul_assoc 3 21 (k * L)]
        _ = ((L - 3 * k) + 3 * k) * (21 * L) := (Nat.add_mul _ _ _).symm
        _ = L * (21 * L) := by rw [hLsub3]
        _ = 21 * (L * L) := by rw [← Nat.mul_assoc, Nat.mul_comm L 21, Nat.mul_assoc]
    rw [hl] at h1; omega
  -- Key quadratic: `337 * (k * L) + 250 * (k * k) ≤ 79 * (L * L)` since `170004 ≥ 156250`!
  have hquad : 337 * (k * L) + 250 * (k * k) ≤ 79 * (L * L) := by
    have h79_337 : 1371 * k ≤ 25 * (79 * L - 337 * k) := by omega
    have hprod := Nat.mul_le_mul hL_lo h79_337
    have hl : 124 * k * (1371 * k) = 170004 * (k * k) := by
      rw [Nat.mul_assoc 124 k (1371 * k), ← Nat.mul_assoc k 1371 k, Nat.mul_comm k 1371,
          Nat.mul_assoc 1371 k k, ← Nat.mul_assoc 124 1371 (k * k)]
    have hr : 25 * L * (25 * (79 * L - 337 * k)) + 625 * (337 * (k * L)) = 625 * (79 * (L * L)) := by
      have h1 : 25 * L * (25 * (79 * L - 337 * k)) = 625 * (L * (79 * L - 337 * k)) := by
        rw [Nat.mul_assoc 25 L (25 * (79 * L - 337 * k)), ← Nat.mul_assoc L 25 (79 * L - 337 * k),
            Nat.mul_comm L 25, Nat.mul_assoc 25 L (79 * L - 337 * k),
            ← Nat.mul_assoc 25 25 (L * (79 * L - 337 * k))]
      have h2 : L * (79 * L - 337 * k) + 337 * (k * L) = 79 * (L * L) := by
        calc L * (79 * L - 337 * k) + 337 * (k * L)
            = L * (79 * L - 337 * k) + L * (337 * k) := by
                congr 1; rw [Nat.mul_comm L (337 * k), Nat.mul_assoc]
          _ = L * ((79 * L - 337 * k) + 337 * k) := (Nat.mul_add _ _ _).symm
          _ = L * (79 * L) := by rw [show (79 * L - 337 * k) + 337 * k = 79 * L by omega]
          _ = 79 * (L * L) := by rw [← Nat.mul_assoc, Nat.mul_comm L 79, Nat.mul_assoc]
      rw [h1, ← Nat.mul_add 625, h2]
    rw [hl] at hprod
    omega
  omega

/-- Pure-`Nat` arithmetic core for Branch H (`G_0(γ, α̃, k) > 0` for `k ≥ 26`, `25*L ≥ 124*k`, `L < 5*k`, `25*A1 ≥ 21*L`). -/
theorem branchH_G0_margin_core (k L bw A1 C' : Nat)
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
  -- Exact rational bound `18092 * k^2 ≥ 470392 * k > 406250 * k ≥ 625 * (250 * L - 600 * k)`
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

/-! ## 2. Exact Drop-Weight Identities & `(E2)` Cut Bound on `ChildAtomInstance` -/

/-- Dropping `D` at `v1` can only decrease `L_w(z)` for `w ≠ v1`. -/
theorem drop_z_weight_mono_ne {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) {w : Fin n'} (hne : w ≠ v1) :
    dropWeightSum inst v1 D w ≤ stdWeightSum0 inst v1 w := by
  unfold dropWeightSum stdWeightSum0
  apply sumFin_le_pub
  intro h
  have hw_eq : childEdgeWeight inst v1 D h w = childEdgeWeight inst v1 setEmpty h w := by
    unfold childEdgeWeight
    rw [dropInc_eq_of_ne_v1 inst v1 D h hne, dropInc_eq_of_ne_v1 inst v1 setEmpty h hne]
  have hnum_le : stdWeightNum inst D h ≤ stdWeightNum inst setEmpty h := by
    unfold stdWeightNum setEmpty
    cases isH0_3 inst h <;> cases D h <;> cases isH0Plus inst h <;> simp <;> omega
  rw [hw_eq]
  exact Nat.mul_le_mul_left _ hnum_le

/-- Exact drop identity at `v1`: each edge in `D` drops `2 * L * L_{v1}(z)` by exactly `6 * k`. -/
theorem drop_z_weight_exact_v1 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (hvalid : IsValidDrop inst v1 D) :
    dropWeightSum inst v1 D v1 + 6 * (k * setCard D) = stdWeightSum0 inst v1 v1 := by
  unfold dropWeightSum stdWeightSum0 setCard
  rw [← Nat.mul_assoc, ← listSum_ite_const_pub _ _ (6 * k), ← sumFin_eq_listSum, ← sumFin_add_pub]
  apply sumFin_congr_pub
  intro h
  cases hDh : D h
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold childEdgeWeight stdWeightNum
    rw [dropInc_eq_of_not_D inst v1 D hDh, dropInc_eq_of_not_D inst v1 setEmpty rfl, hDh]
    rfl
  · have ⟨h3, hv1⟩ := hvalid h hDh
    have hH : isH0Plus inst h = true := by
      unfold isH0Plus isH0_3 AtomEdgeKind.isH0Plus at *
      cases hk' : inst.kind h <;> rw [hk'] at h3 <;> dsimp only at h3 ⊢ <;> first | rfl | cases h3
    have hQ : isQ inst h = false := by
      unfold isQ isH0_3 AtomEdgeKind.isQEdge at *
      cases hk' : inst.kind h <;> rw [hk'] at h3 <;> dsimp only at h3 ⊢ <;> first | rfl | cases h3
    have hdf : dropInc inst v1 D h v1 = false := by
      unfold dropInc; rw [hDh, beq_self_eq_true]; rfl
    have hde : dropInc inst v1 setEmpty h v1 = true := by
      rw [dropInc_eq_of_not_D inst v1 setEmpty rfl, hv1]
    unfold childEdgeWeight stdWeightNum
    rw [hH, hQ, h3, hdf, hde]
    unfold setEmpty
    simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, Nat.zero_mul, Nat.zero_add]
    omega

/-- Exact State 3 weight bound at `v1` in terms of `R = {h ∈ H0_3 \ D : v1 ∈ h}`. -/
theorem drop_z_weight_state3_ub {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (hvalid : IsValidDrop inst v1 D)
    (hdeg : inst.vertexDeg v1 = L) :
    let R : Fin M → Bool := fun h => isH0_3 inst h && !D h && inst.inc h v1
    dropWeightSum inst v1 D v1 + 4 * (k * inst.bUsed v1) + 4 * (k * b0 inst v1) +
      3 * (k * cv inst v1) + 4 * (k * setCard D) ≤
    4 * (k * L) + 2 * (k * setCard R) := by
  intro R
  have hdrop_cnt : (List.finRange M).countP (fun h => isH0Plus inst h && dropInc inst v1 D h v1) + setCard D =
      hv inst v1 := by
    unfold setCard hv
    rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_add_pub]
    apply sumFin_congr_pub; intro h
    cases hDh : D h
    · rw [dropInc_eq_of_not_D inst v1 D hDh]; simp [b2n]
    · have ⟨h3, hv1⟩ := hvalid h hDh
      have hH : isH0Plus inst h = true := by
        unfold isH0Plus isH0_3 AtomEdgeKind.isH0Plus at *
        cases hk' : inst.kind h <;> rw [hk'] at h3 <;> dsimp only at h3 ⊢ <;> first | rfl | cases h3
      have hdf : dropInc inst v1 D h v1 = false := by unfold dropInc; rw [hDh, beq_self_eq_true]; rfl
      rw [hH, hv1, hdf]; rfl
  have hsum_le : dropWeightSum inst v1 D v1 ≤
      4 * (k * (List.finRange M).countP (fun h => isH0Plus inst h && dropInc inst v1 D h v1)) +
      2 * (k * setCard R) + k * cv inst v1 := by
    unfold dropWeightSum setCard cv ChildAtomInstance.totalQ
    rw [← Nat.mul_assoc 4 k, ← Nat.mul_assoc 2 k,
        ← listSum_ite_const_pub _ _ (4 * k), ← listSum_ite_const_pub _ _ (2 * k),
        ← listSum_ite_const_pub _ _ k,
        ← sumFin_eq_listSum, ← sumFin_eq_listSum, ← sumFin_eq_listSum,
        ← sumFin_add_pub, ← sumFin_add_pub]
    apply sumFin_le_pub; intro h
    unfold childEdgeWeight stdWeightNum R
    cases hH : isH0Plus inst h
    · have hQ : isQ inst h = true := by
        unfold isH0Plus isQ AtomEdgeKind.isH0Plus AtomEdgeKind.isQEdge at *
        cases hk' : inst.kind h <;> rw [hk'] at hH <;> dsimp only at hH ⊢ <;> first | rfl | cases hH
      have h3 : isH0_3 inst h = false := by
        unfold isH0Plus isH0_3 AtomEdgeKind.isH0Plus at *
        cases hk' : inst.kind h <;> rw [hk'] at hH <;> dsimp only at hH ⊢ <;> first | rfl | cases hH
      have hQ' : (inst.kind h).isQEdge = true := hQ
      rw [hQ, hQ', h3]; cases inst.inc h v1 <;> simp
    · have hQ : isQ inst h = false := by
        unfold isH0Plus isQ AtomEdgeKind.isH0Plus AtomEdgeKind.isQEdge at *
        cases hk' : inst.kind h <;> rw [hk'] at hH <;> dsimp only at hH ⊢ <;> first | rfl | cases hH
      rw [hQ]
      cases hD : D h
      · rw [dropInc_eq_of_not_D inst v1 D hD]
        cases isH0_3 inst h <;> cases inst.inc h v1 <;> simp <;> omega
      · have hdf : dropInc inst v1 D h v1 = false := by unfold dropInc; rw [hD, beq_self_eq_true]; rfl
        rw [hdf]; simp
  have hdecomp := vertexDeg_decomp inst v1
  unfold bTot at hdecomp
  unfold b0
  have hmul : 4 * (k * hv inst v1) + 4 * (k * inst.bUsed v1) + 4 * (k * inst.b2FreeAt v1) + 4 * (k * cv inst v1) =
      4 * (k * L) := by
    have hsumL : hv inst v1 + inst.bUsed v1 + inst.b2FreeAt v1 + cv inst v1 = L := by omega
    calc 4 * (k * hv inst v1) + 4 * (k * inst.bUsed v1) + 4 * (k * inst.b2FreeAt v1) + 4 * (k * cv inst v1)
        = 4 * (k * (hv inst v1 + inst.bUsed v1 + inst.b2FreeAt v1 + cv inst v1)) := by simp only [Nat.mul_add]
      _ = 4 * (k * L) := by rw [hsumL]
  have hmul2 : 4 * (k * (List.finRange M).countP (fun h => isH0Plus inst h && dropInc inst v1 D h v1)) +
      4 * (k * setCard D) = 4 * (k * hv inst v1) := by
    rw [← Nat.mul_add, ← Nat.mul_add, hdrop_cnt]
  omega

/-- Number of edges in `H0Plus` hitting exactly `2` parts of `qPart` under `dropInc inst v1 D`. -/
def dropE2Count {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (qPart : Fin n' → Fin n') : Nat :=
  (List.finRange M).countP (fun h => isH0Plus inst h && decide (partsHit (dropInc inst v1 D) qPart h = 2))

/-- **Cut Inequality `(E2)`:** Given `Bmax` and `Qi` from Lemma 5.1 with `Q := meetPart Qi`,
    `q := numParts Q ≥ 2`, `e2 + (q - 1) * L ≤ 3 * (k * (q - 1)) + 2 * |D| + Ctot`. -/
theorem drop_e2_bound_of_Bmax {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (hvalid : IsValidDrop inst v1 D)
    (Bmax : Fin M → Bool) (Qi : Fin k → Fin n' → Fin n')
    (hB_sub : ∀ h : Fin M, isH0Plus inst h = true →
      crossesPart (dropInc inst v1 D) (meetPart Qi) h = true → Bmax h = true)
    (hB_card : setCard Bmax = sumFin k (fun i => numParts (Qi i) - 1))
    (hq : 2 ≤ numParts (meetPart Qi)) :
    let qPart := meetPart Qi
    let q := numParts qPart
    dropE2Count inst v1 D qPart + (q - 1) * L ≤
      3 * (k * (q - 1)) + 2 * setCard D + Ctot inst := by
  intro qPart q
  let e2 := dropE2Count inst v1 D qPart
  let e3 := (List.finRange M).countP (fun h => isH0Plus inst h && decide (3 ≤ partsHit (dropInc inst v1 D) qPart h))
  -- Step 1: `e2 + e3 = eCross1 (dropInc) H0Plus qPart ≤ setCard Bmax ≤ k * (q - 1)`
  have he23_eq : e2 + e3 = eCross1 (dropInc inst v1 D) (isH0Plus inst) qPart := by
    unfold e2 e3 dropE2Count eCross1
    rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_add_pub]
    apply sumFin_congr_pub; intro h
    cases hH : isH0Plus inst h
    · rfl
    · simp only [Bool.true_and]
      have hcr_iff := crossesPart_iff_two_le_partsHit (dropInc inst v1 D) qPart h
      cases hcr : crossesPart (dropInc inst v1 D) qPart h
      · have hlt2 : partsHit (dropInc inst v1 D) qPart h < 2 := by
          cases Nat.lt_or_ge (partsHit (dropInc inst v1 D) qPart h) 2 with
          | inl hlt => exact hlt
          | inr hge => rw [hcr_iff.mpr hge] at hcr; cases hcr
        have h1 : decide (partsHit (dropInc inst v1 D) qPart h = 2) = false := by
          cases h' : decide (partsHit (dropInc inst v1 D) qPart h = 2)
          · rfl
          · have := of_decide_eq_true h'; omega
        have h2 : decide (3 ≤ partsHit (dropInc inst v1 D) qPart h) = false := by
          cases h' : decide (3 ≤ partsHit (dropInc inst v1 D) qPart h)
          · rfl
          · have := of_decide_eq_true h'; omega
        rw [h1, h2]; rfl
      · have hge2 := hcr_iff.mp hcr
        cases Nat.eq_or_lt_of_le hge2 with
        | inl heq2 =>
          have h2' : partsHit (dropInc inst v1 D) qPart h = 2 := heq2.symm
          rw [h2']; simp [b2n]
        | inr hgt2 =>
          have hne2 : decide (partsHit (dropInc inst v1 D) qPart h = 2) = false := by
            cases h' : decide (partsHit (dropInc inst v1 D) qPart h = 2)
            · rfl
            · have := of_decide_eq_true h'; omega
          have hge3 : decide (3 ≤ partsHit (dropInc inst v1 D) qPart h) = true := decide_eq_true (by omega)
          rw [hne2, hge3]; rfl
  have he23_le_B : e2 + e3 ≤ setCard Bmax := by
    rw [he23_eq]; unfold eCross1 setCard
    apply countP_le_of_imp
    intro h hh
    have ⟨hH, hcr⟩ := (Bool.and_eq_true _ _).mp hh
    exact hB_sub h hH hcr
  have hB_le : setCard Bmax ≤ k * (q - 1) := by
    rw [hB_card]
    have h1 : sumFin k (fun i => numParts (Qi i) - 1) ≤ sumFin k (fun _ => q - 1) :=
      sumFin_le_pub (fun i => by
        have hle_i : numParts (Qi i) ≤ q := numParts_le_meetPart Qi i
        exact Nat.sub_le_sub_right hle_i 1)
    rw [sumFin_const_pub, Nat.mul_comm] at h1
    exact h1
  -- Step 2: `(q - 1) * L ≤ 2 * e2 + 3 * e3 + 2 * setCard D + Ctot inst` via `(⋆)` and `drop_partsHit_loss`
  have hstar := cut_identity_star_ge2 inst hq
  rw [cutSumH0Plus_eq_partsHit] at hstar
  have hQle : eCross1 inst.inc (isQ inst) (meetPart Qi) ≤ Ctot inst := by
    unfold eCross1 Ctot
    exact countP_le_of_imp _ _ (fun h hh => ((Bool.and_eq_true _ _).mp hh).1) _
  have hH_le : sumFin M (fun h => if isH0Plus inst h && crossesPart inst.inc (meetPart Qi) h then partsHit inst.inc (meetPart Qi) h else 0) ≤
      2 * e2 + 3 * e3 + 2 * setCard D := by
    unfold e2 e3 dropE2Count setCard
    rw [← listSum_ite_const_pub _ _ 2, ← listSum_ite_const_pub _ _ 3, ← listSum_ite_const_pub _ _ 2,
        ← sumFin_eq_listSum, ← sumFin_eq_listSum, ← sumFin_eq_listSum,
        ← sumFin_add_pub, ← sumFin_add_pub]
    apply sumFin_le_pub; intro h
    dsimp only [qPart]
    cases hH : isH0Plus inst h
    · simp
    · simp only [Bool.true_and]
      have hcard_le3 : setCard (inst.inc h) ≤ 3 := by
        have hc := inst.inc_card h
        cases hk' : inst.kind h <;> rw [hk'] at hc <;> dsimp only at hc <;> omega
      have hph_le3 : partsHit inst.inc (meetPart Qi) h ≤ 3 := Nat.le_trans (partsHit_le_card _ _ _) hcard_le3
      cases hD : D h
      · have hinc_eq : dropInc inst v1 D h = inst.inc h := funext (dropInc_eq_of_not_D inst v1 D hD)
        have hph_eq : partsHit (dropInc inst v1 D) (meetPart Qi) h = partsHit inst.inc (meetPart Qi) h := by
          unfold partsHit; simp only [hinc_eq]
        rw [hph_eq]
        cases hcr : crossesPart inst.inc (meetPart Qi) h
        · simp
        · simp only [↓reduceIte]
          have hge2 := (crossesPart_iff_two_le_partsHit inst.inc (meetPart Qi) h).mp hcr
          cases Nat.eq_or_lt_of_le hge2 with
          | inl heq2 => rw [heq2.symm]; simp
          | inr hgt2 =>
            have h3 : partsHit inst.inc (meetPart Qi) h = 3 := by omega
            rw [h3]; simp
      · have hloss := drop_partsHit_loss inst v1 D hvalid (meetPart Qi) hD
        have hcard_d := dropInc_card_of_D inst v1 D hvalid hD
        have hph_d : partsHit (dropInc inst v1 D) (meetPart Qi) h ≤ 2 := hcard_d ▸ partsHit_le_card _ _ _
        cases hcr_d : crossesPart (dropInc inst v1 D) (meetPart Qi) h
        · rw [hcr_d] at hloss
          cases hcr_o : crossesPart inst.inc (meetPart Qi) h <;> simp [hcr_o] at hloss ⊢ <;> omega
        · have hge2_d := (crossesPart_iff_two_le_partsHit _ (meetPart Qi) h).mp hcr_d
          have h2_d : partsHit (dropInc inst v1 D) (meetPart Qi) h = 2 := by omega
          rw [hcr_d] at hloss
          rw [h2_d] at hloss ⊢
          cases hcr_o : crossesPart inst.inc (meetPart Qi) h <;> simp [hcr_o] at hloss ⊢ <;> omega
  change (q - 1) * L ≤ _ at hstar
  omega

/-- If `R ⊆ Bmax` and no edge in `R` meets 3 distinct parts of `qPart`, then `|R| ≤ dropE2Count`. -/
theorem card_R_le_e2_of_no_threePart {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (qPart : Fin n' → Fin n')
    (R : Fin M → Bool)
    (hR_def : ∀ h, R h = true → isH0_3 inst h = true ∧ D h = false ∧ inst.inc h v1 = true)
    (hR_cross : ∀ h, R h = true → crossesPart (dropInc inst v1 D) qPart h = true)
    (hno3 : ¬ ∃ e : Fin M, R e = true ∧
      ∃ x y : Fin n', dropInc inst v1 D e x = true ∧ dropInc inst v1 D e y = true ∧
        qPart v1 ≠ qPart x ∧ qPart v1 ≠ qPart y ∧ qPart x ≠ qPart y) :
    setCard R ≤ dropE2Count inst v1 D qPart := by
  unfold setCard dropE2Count
  apply countP_le_of_imp
  intro h hRh
  have ⟨h3, hDf, hv1⟩ := hR_def h hRh
  have hH : isH0Plus inst h = true := by
    unfold isH0Plus isH0_3 AtomEdgeKind.isH0Plus at *
    cases hk' : inst.kind h <;> rw [hk'] at h3 <;> dsimp only at h3 ⊢ <;> first | rfl | cases h3
  have hcr := hR_cross h hRh
  have hge2 := (crossesPart_iff_two_le_partsHit (dropInc inst v1 D) qPart h).mp hcr
  have hcard3 : setCard (dropInc inst v1 D h) = 3 := by
    have hinc_eq : dropInc inst v1 D h = inst.inc h := funext (dropInc_eq_of_not_D inst v1 D hDf)
    rw [hinc_eq]
    have hc := inst.inc_card h; unfold isH0_3 at h3
    cases hk' : inst.kind h <;> rw [hk'] at h3 hc <;> dsimp only at h3 hc <;> first | exact hc | cases h3
  have hle3 : partsHit (dropInc inst v1 D) qPart h ≤ 3 := hcard3 ▸ partsHit_le_card _ _ _
  have heq2 : partsHit (dropInc inst v1 D) qPart h = 2 := by
    cases Nat.eq_or_lt_of_le hge2 with
    | inl h2 => exact h2.symm
    | inr hgt2 =>
      exfalso
      apply hno3
      have hrem := countP_remove_one
        (fun c => (List.finRange n').any (fun x => dropInc inst v1 D h x && (qPart x == c)))
        (noDup_finRange n') (mem_finRange (qPart v1))
      have hv1_hit : (List.finRange n').any (fun x => dropInc inst v1 D h x && (qPart x == qPart v1)) = true :=
        List.any_eq_true.mpr ⟨v1, mem_finRange v1, by
          rw [dropInc_eq_of_not_D inst v1 D hDf, hv1, beq_self_eq_true]; rfl⟩
      rw [hv1_hit] at hrem
      unfold partsHit at hgt2; unfold b2n at hrem; simp at hrem
      have hge2_rem : 2 ≤ (List.finRange n').countP (fun c =>
          (c != qPart v1) && (List.finRange n').any (fun x => dropInc inst v1 D h x && (qPart x == c))) := by
        omega
      have ⟨ca, cb, hneab, hca, hcb⟩ := (setCard_ge_two_iff _).mp hge2_rem
      have ⟨hca_ne, hca_any⟩ := (Bool.and_eq_true _ _).mp hca
      have ⟨hcb_ne, hcb_any⟩ := (Bool.and_eq_true _ _).mp hcb
      have ⟨x, _, hxp⟩ := List.any_eq_true.mp hca_any
      have ⟨y, _, hyp⟩ := List.any_eq_true.mp hcb_any
      have ⟨hdx, hqx⟩ := (Bool.and_eq_true _ _).mp hxp
      have ⟨hdy, hqy⟩ := (Bool.and_eq_true _ _).mp hyp
      have hqx_eq : qPart x = ca := beq_iff_eq.mp hqx
      have hqy_eq : qPart y = cb := beq_iff_eq.mp hqy
      refine ⟨h, hRh, x, y, hdx, hdy, ?_, ?_, ?_⟩
      · intro heq; rw [← heq] at hqx_eq; rw [← hqx_eq] at hca_ne; simp at hca_ne
      · intro heq; rw [← heq] at hqy_eq; rw [← hqy_eq] at hcb_ne; simp at hcb_ne
      · rw [hqx_eq, hqy_eq]; exact hneab
  rw [hH, decide_eq_true heq2]; rfl

/-! ## 3. Complete Step 5.3 (Branch L: Greedy Smart Drop-`v1`) -/

/-- Lemma 5.1 Coloop / `B_max` interface consumed from WS3 (`Kriesell.ClaimCMatroids` / `GenHyperPacking`). -/
def SmartDropColoopHyp : Prop :=
  ∀ {k L n' M : Nat} (inst : ChildAtomInstance k L n' M),
    3 ≤ k → 3 ≤ n' →
    ∀ (v1 : Fin n') (D : Fin M → Bool),
      IsValidDrop inst v1 D →
      (dropMatroidUnion inst v1 D).rank setUniv = k * (n' - 1) →
      ∀ (R : Fin M → Bool),
        (∀ e : Fin M, R e = true →
          isH0_3 inst e = true ∧ D e = false ∧ inst.inc e v1 = true ∧
          (dropMatroidUnion inst v1 (setInsert e D)).rank setUniv < k * (n' - 1)) →
        ∃ (Bmax : Fin M → Bool) (Qi : Fin k → Fin n' → Fin n'),
          let Q := meetPart Qi
          setSub R Bmax ∧
          (∀ h : Fin M, Bmax h = true ↔
            (isH0Plus inst h = true ∧ crossesPart (dropInc inst v1 D) Q h = true) ∨
            ∃ i : Fin k, isEi inst i h = true ∧ crossesPart inst.inc (Qi i) h = true) ∧
          setCard Bmax = sumFin k (fun i => numParts (Qi i) - 1) ∧
          (numParts Q = 2 → setCard R ≤ k) ∧
          (numParts Q = 3 →
            (∃ e : Fin M, R e = true ∧
              ∃ x y : Fin n', dropInc inst v1 D e x = true ∧ dropInc inst v1 D e y = true ∧
                Q v1 ≠ Q x ∧ Q v1 ≠ Q y ∧ Q x ≠ Q y) →
            setCard R ≤ k)

/-- Elementary finite bounded-maximum helper (private to Claim C). -/
private theorem exists_max_bounded_C {α : Type u} (P : α → Prop) (f : α → Nat) :
    ∀ B : Nat, (∃ a, P a) → (∀ a, P a → f a ≤ B) →
      ∃ a, P a ∧ ∀ b, P b → f b ≤ f a
  | 0, ⟨a0, ha0⟩, hB =>
      ⟨a0, ha0, fun b hb => by have := hB b hb; omega⟩
  | B + 1, h0, hB => by
      cases Classical.em (∃ a, P a ∧ f a = B + 1) with
      | inl hex =>
          rcases hex with ⟨a, ha, hfa⟩
          exact ⟨a, ha, fun b hb => by have := hB b hb; omega⟩
      | inr hno =>
          apply exists_max_bounded_C P f B h0
          intro a ha
          have hle := hB a ha
          have hne : f a ≠ B + 1 := fun heq => hno ⟨a, ha, heq⟩
          omega

/-- Universal rank upper bound `(dropMatroidUnion inst v1 D).rank setUniv ≤ k * (n' - 1)`. -/
theorem dropMatroidUnion_rank_le {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hn0 : 0 < n') (v1 : Fin n') (D : Fin M → Bool) :
    (dropMatroidUnion inst v1 D).rank setUniv ≤ k * (n' - 1) := by
  let trivP : Fin k → Fin n' → Fin n' := fun _ _ => ⟨0, hn0⟩
  have h := loreaUnion_rank_le_dual (childInc inst v1 D) setUniv trivP
  have hnp : ∀ i : Fin k, numParts (trivP i) = 1 := by
    intro i; unfold numParts trivP
    have hcongr : (List.finRange n').countP (fun c => (List.finRange n').any (fun _ => (⟨0, hn0⟩ : Fin n') == c)) =
        (List.finRange n').countP (fun c => c == (⟨0, hn0⟩ : Fin n')) := by
      apply countP_congr; intro c _
      cases hc : (c == (⟨0, hn0⟩ : Fin n'))
      · cases hany : (List.finRange n').any (fun _ => (⟨0, hn0⟩ : Fin n') == c)
        · rfl
        · have ⟨_, _, h0c⟩ := List.any_eq_true.mp hany
          rw [(beq_iff_eq.mp h0c).symm, beq_self_eq_true] at hc; cases hc
      · exact List.any_eq_true.mpr ⟨⟨0, hn0⟩, mem_finRange _, by rw [beq_iff_eq.mp hc, beq_self_eq_true]⟩
    rw [hcongr, countP_finRange_beq]
  have hec : eCross (childInc inst v1 D) setUniv trivP = 0 := by
    unfold eCross crossesAny crossesPart trivP
    apply countP_eq_zero_of_false; intro h
    have hfalse : ∀ {α : Type} (l : List α), l.any (fun _ => false) = false := by
      intro α l; induction l with | nil => rfl | cons _ _ ih => exact ih
    simp only [bne_self_eq_false, Bool.and_false, hfalse, setUniv]
  rw [hec, Nat.add_zero] at h
  have hsum : sumFin k (fun i => n' - numParts (trivP i)) = k * (n' - 1) := by
    have h1 : sumFin k (fun i => n' - numParts (trivP i)) = sumFin k (fun _ => n' - 1) :=
      sumFin_congr_pub (fun i => by rw [hnp i])
    rw [h1, sumFin_const_pub, Nat.mul_comm]
  rw [hsum] at h; unfold dropMatroidUnion; exact h

/-- **Step 5.3 (`child_atom_branchL`):** Complete proof of Branch L (`25 * (2 * b1 + c1) < 21 * L`,
    Route 2 `L < k * Ctot`) on any `n' ≥ 3` child atom for `k ≥ 26`, odd `L` with `124 * k ≤ 25 * L`
    and `L < 5 * k`, given Lemma 5.1 (`SmartDropColoopHyp`). -/
theorem child_atom_branchL (hcoloop : SmartDropColoopHyp)
    {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hk : 26 ≤ k) (hodd : L % 2 = 1) (hL_lo : 124 * k ≤ 25 * L) (hL_hi : L < 5 * k)
    (hn' : 3 ≤ n')
    (hC_gt : L < k * Ctot inst)
    (v1 : Fin n') (hv1_tight : Vtight inst v1 = true)
    (hv1_neg : L * childTLP inst v1 < stdWeightSum0 inst v1 v1 + 2 * (k * Ctot inst - L))
    (halpha : 25 * (2 * inst.bUsed v1 + cv inst v1) < 21 * L) :
    Nonempty (ChildAtomSolution k L n' M inst) := by
  have hk3 : 3 ≤ k := by omega
  have hL4 : 4 * k ≤ L := by omega
  have hLpos : 0 < L := by omega
  have hn0 : 0 < n' := by omega
  have hglob := global_balance_star0 inst
  have hv1_deg : inst.vertexDeg v1 = L := of_decide_eq_true ((Bool.and_eq_true _ _).mp hv1_tight).1
  have hv1_b0lt : inst.b2FreeAt v1 < k - 2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hv1_tight).2
  have hTC_v1 := tight_vertex_TC inst hn' hv1_deg
  unfold bTot at hTC_v1
  -- Extract maximal full-rank valid drop `D` of size `d ≤ dCap`
  let dCap : Nat := branchLDCap inst v1
  let IsGoodDrop : (Fin M → Bool) → Prop := fun D =>
    IsValidDrop inst v1 D ∧ setCard D ≤ dCap ∧
    (dropMatroidUnion inst v1 D).rank setUniv = k * (n' - 1)
  have hempty_good : IsGoodDrop setEmpty :=
    ⟨(fun _ h => by cases h), by rw [setCard_setEmpty]; exact Nat.zero_le _,
      standard_union_full_rank inst hk3 hL4 hn' v1⟩
  have ⟨D, ⟨hvalid, hd_le_cap, hrank⟩, hD_max⟩ :=
    exists_max_bounded_C IsGoodDrop setCard dCap ⟨setEmpty, hempty_good⟩ (fun _ h => h.2.1)
  let d := setCard D
  -- Polymatroid deficit + base extension on `dropMatroidUnion inst v1 D`
  have ⟨y1, y, _, hy_base, hy1_le_z, hy1_le_y, hy_def⟩ :=
    dropMatroidUnion_deficit_and_base inst hk3 hL4 hn' v1 D hvalid hrank
  have hdef_eq : dropDeficitNum inst D = k * (2 * d + Ctot inst) - L := by
    unfold dropDeficitNum
    change natMax (2 * k * d) (k * (2 * d + Ctot inst) - L) = k * (2 * d + Ctot inst) - L
    have hle : 2 * k * d ≤ k * (2 * d + Ctot inst) - L := by
      rw [Nat.mul_add]
      have : k * (2 * d) = 2 * k * d := by rw [← Nat.mul_assoc, Nat.mul_comm k 2]
      omega
    exact natMax_eq_right hle
  have h2kdC : 2 * (k * (2 * d + Ctot inst)) = 4 * (k * d) + 2 * (k * Ctot inst) := by
    rw [Nat.mul_add, Nat.mul_add]
    have h1 : 2 * (k * (2 * d)) = 4 * (k * d) := by
      rw [← Nat.mul_assoc k 2 d, Nat.mul_comm k 2, Nat.mul_assoc 2 k d, ← Nat.mul_assoc 2 2 (k * d)]
    omega
  have hdef_sub : L ≤ k * (2 * d + Ctot inst) := by rw [Nat.mul_add]; omega
  -- Key ceiling bounds on `d ≤ dCap ≤ branchLDNeed inst v1`
  have hd_le_u : d ≤ k - 2 - b0 inst v1 := Nat.le_trans hd_le_cap (natMin_le_left _ _)
  have hd_le_need : d ≤ branchLDNeed inst v1 := Nat.le_trans hd_le_cap (natMin_le_right _ _)
  have hceil := mul_ceilDiv_bounds (a := 2 * k) (x := negM2L inst v1) (by omega)
  have h4kd_ub : 4 * (k * d) ≤ 2 * negM2L inst v1 + 4 * k - 2 := by
    have h1 : 2 * k * d ≤ 2 * k * branchLDNeed inst v1 := Nat.mul_le_mul_left (2 * k) hd_le_need
    have h2 : 4 * (k * d) = 2 * (2 * k * d) := by rw [Nat.mul_assoc 2 k d, ← Nat.mul_assoc 2 2 (k * d)]
    unfold branchLDNeed at h1
    omega
  -- Active vertex set: exclude `v1` in State 1 (`b0 v1 + d = k - 2`), keep all `Vtight` in States 2 & 3!
  let W_act : Fin n' → Bool :=
    if b0 inst v1 + d = k - 2 then fun v => Vtight inst v && (v != v1) else Vtight inst
  apply childAtomSolution_of_dropBase inst hk3 hL4 hn' v1 D hvalid hrank
    W_act y hy_base
    (fun v hv => by
      unfold W_act at hv
      split at hv
      · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hv).1).1
      · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hv).1)
    (fun v hdeg hvF => by
      cases Classical.em (v = v1) with
      | inl hvv1 =>
        subst v
        simp only [beq_self_eq_true, ↓reduceIte]
        unfold W_act at hvF
        split at hvF
        · next heq => omega
        · next hne =>
          have hltF : decide (inst.b2FreeAt v1 < k - 2) = false := by
            unfold Vtight at hvF
            rw [decide_eq_true hv1_deg, Bool.true_and] at hvF; exact hvF
          rw [decide_eq_true hv1_b0lt] at hltF; cases hltF
      | inr hvne =>
        have hVtF : Vtight inst v = false := by
          unfold W_act at hvF
          split at hvF
          · dsimp only at hvF; rw [bne_eq_true_of_ne hvne, Bool.and_true] at hvF; exact hvF
          · exact hvF
        have hltF : decide (inst.b2FreeAt v < k - 2) = false := by
          unfold Vtight at hVtF; rw [decide_eq_true hdeg, Bool.true_and] at hVtF; exact hVtF
        unfold b0
        cases Nat.lt_or_ge (inst.b2FreeAt v) (k - 2) with
        | inl hlt => rw [decide_eq_true hlt] at hltF; cases hltF
        | inr hge => omega)
  -- Verify LP margin for every `v ∈ W_act`
  intro v hvW
  have hdeg : inst.vertexDeg v = L := by
    unfold W_act at hvW
    split at hvW
    · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hvW).1).1
    · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hvW).1
  have hTC_v := tight_vertex_TC inst hn' hdeg
  unfold bTot at hTC_v
  apply lp_deg_of_nat_margin inst hLpos v1 D y1 y (dropDeficitNum inst D)
    hy1_le_z hy1_le_y hy_def v _
  rw [hdef_eq]
  change dropWeightSum inst v1 D v + 2 * (k * (2 * d + Ctot inst) - L) ≤ L * childTLP inst v
  cases Classical.em (v = v1) with
  | inr hvne =>
    -- **Part 1:** Every `w ∈ V_tight \ {v1}` passes in ALL termination states!
    have hmono := drop_z_weight_mono_ne inst v1 D hvne
    have hzub_w := drop_z_weight_ub_general inst v1 setEmpty (fun _ h => by cases h) hdeg
    have hzub_1 := drop_z_weight_ub_general inst v1 setEmpty (fun _ h => by cases h) hv1_deg
    rw [setCard_setEmpty] at hzub_w hzub_1
    have hdv_w : (if v == v1 then 0 else 0) = 0 := by split <;> rfl
    have hdv_1 : (if v1 == v1 then 0 else 0) = 0 := by split <;> rfl
    rw [hdv_w, Nat.mul_zero, Nat.mul_zero, Nat.add_zero] at hzub_w
    rw [hdv_1, Nat.mul_zero, Nat.mul_zero, Nat.add_zero] at hzub_1
    change stdWeightSum0 inst v1 v + _ + _ + _ ≤ _ at hzub_w
    change stdWeightSum0 inst v1 v1 + _ + _ + _ ≤ _ at hzub_1
    have hetaw : (if 0 < cv inst v then 1 else 0) ≤ 1 := by split <;> omega
    have heta1 : (if 0 < cv inst v1 then 1 else 0) ≤ 1 := by split <;> omega
    have hTLP_w := mul_TLP_identity k L (inst.bUsed v) (cv inst v) (if 0 < cv inst v then 1 else 0)
      hk3 hL4 (by omega) hetaw
    have hTLP_1 := mul_TLP_identity k L (inst.bUsed v1) (cv inst v1) (if 0 < cv inst v1 then 1 else 0)
      hk3 hL4 (by omega) heta1
    change L * childTLP inst v + _ + _ + _ = _ at hTLP_w
    change L * childTLP inst v1 + _ + _ + _ = _ at hTLP_1
    have hbal : inst.bUsed v + inst.bUsed v1 + Ctot inst ≤ L - k + 2 := by
      have hsum2 := sumFin_add_two_le_pub (fun x => inst.bUsed x) hvne
      omega
    have h6kC : 6 * (k * Ctot inst) + 6 * (k * inst.bUsed v) + 6 * (k * inst.bUsed v1) + 6 * (k * k) ≤
        6 * (k * L) + 12 * k := by
      have h1 : inst.bUsed v + inst.bUsed v1 + Ctot inst + k ≤ L + 2 := by omega
      have h2 := Nat.mul_le_mul_left (6 * k) h1
      have hl : 6 * k * (inst.bUsed v + inst.bUsed v1 + Ctot inst + k) =
          6 * (k * inst.bUsed v) + 6 * (k * inst.bUsed v1) + 6 * (k * Ctot inst) + 6 * (k * k) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,
            Nat.mul_assoc 6 k (inst.bUsed v), Nat.mul_assoc 6 k (inst.bUsed v1),
            Nat.mul_assoc 6 k (Ctot inst), Nat.mul_assoc 6 k k]
      have hr : 6 * k * (L + 2) = 6 * (k * L) + 12 * k := by
        rw [Nat.mul_add, Nat.mul_assoc 6 k L]; omega
      rw [hl, hr] at h2; omega
    have hcore := branchL_other_vertex_core k L (inst.bUsed v) (cv inst v)
      (inst.bUsed v1) (cv inst v1) (Ctot inst)
      (if 0 < cv inst v then 1 else 0) (if 0 < cv inst v1 then 1 else 0)
      hk hL_lo hL_hi hetaw heta1 hbal (by omega)
    have hneg_def : negM2L inst v1 + L * childTLP inst v1 =
        stdWeightSum0 inst v1 v1 + 2 * (k * Ctot inst - L) := by
      unfold negM2L; omega
    omega
  | inl hvv1 =>
    -- **Part 2:** Vertex `v = v1` (so State 1 is excluded: `b0 inst v1 + d ≠ k - 2`, hence `d < k - 2 - b0 v1`)
    subst v
    have hd_ne_u : b0 inst v1 + d ≠ k - 2 := by
      intro heq
      unfold W_act at hvW; simp only [heq, ↓reduceIte, bne_self_eq_false, Bool.and_false] at hvW
      cases hvW
    have hv1_b0lt' : b0 inst v1 < k - 2 := hv1_b0lt
    cases Nat.eq_or_lt_of_le hd_le_cap with
    | inl hd_eq_cap =>
      -- **State 2:** `d = dCap = branchLDNeed inst v1` (since `d < k - 2 - b0 v1`)!
      have hd_eq_need : d = branchLDNeed inst v1 := by
        have hlt_u : d < k - 2 - b0 inst v1 := by omega
        unfold dCap branchLDCap natMin at hd_eq_cap
        by_cases h1 : k - 2 - b0 inst v1 ≤ branchLDNeed inst v1
        · simp only [h1, ↓reduceIte] at hd_eq_cap; omega
        · simp only [h1, ↓reduceIte] at hd_eq_cap; exact hd_eq_cap
      have hexact := drop_z_weight_exact_v1 inst v1 D hvalid
      change dropWeightSum inst v1 D v1 + 6 * (k * d) = stdWeightSum0 inst v1 v1 at hexact
      have h2kd_ge : negM2L inst v1 ≤ 2 * (k * d) := by
        have h1 := hceil.1
        change negM2L inst v1 ≤ 2 * k * branchLDNeed inst v1 at h1
        rw [← hd_eq_need, Nat.mul_assoc 2 k d] at h1
        exact h1
      have hneg_def : negM2L inst v1 + L * childTLP inst v1 =
          stdWeightSum0 inst v1 v1 + 2 * (k * Ctot inst - L) := by
        unfold negM2L; omega
      omega
    | inr hd_lt_cap =>
      -- **State 3:** `d < dCap` (so `d ≤ k - 3` and every `e ∈ R` is undroppable!)
      have hd_le_k3 : d ≤ k - 3 := by omega
      have hbv1_le : inst.bUsed v1 + Ctot inst ≤ L - k + 2 := by
        have := sumFin_le_of_mem_pub (fun x => inst.bUsed x) v1; omega
      let R : Fin M → Bool := fun h => isH0_3 inst h && !D h && inst.inc h v1
      have hR_def : ∀ h, R h = true → isH0_3 inst h = true ∧ D h = false ∧ inst.inc h v1 = true := by
        intro h hRh
        have ⟨h1, hinc⟩ := (Bool.and_eq_true _ _).mp hRh
        have ⟨h3, hnD⟩ := (Bool.and_eq_true _ _).mp h1
        have hDf : D h = false := by
          cases hd' : D h
          · rfl
          · rw [hd'] at hnD; cases hnD
        exact ⟨h3, hDf, hinc⟩
      have hR_undrop : ∀ e : Fin M, R e = true →
          isH0_3 inst e = true ∧ D e = false ∧ inst.inc e v1 = true ∧
          (dropMatroidUnion inst v1 (setInsert e D)).rank setUniv < k * (n' - 1) := by
        intro e hRe
        have ⟨h3, hDf, hinc⟩ := hR_def e hRe
        refine ⟨h3, hDf, hinc, ?_⟩
        have hle := dropMatroidUnion_rank_le inst hn0 v1 (setInsert e D)
        cases Nat.lt_or_eq_of_le hle with
        | inl hlt => exact hlt
        | inr heq =>
          exfalso
          have hval' : IsValidDrop inst v1 (setInsert e D) := by
            intro h hh
            unfold setInsert at hh
            cases (Bool.or_eq_true _ _).mp hh with
            | inl he => rw [beq_iff_eq.mp he]; exact ⟨h3, hinc⟩
            | inr hDh => exact hvalid h hDh
          have hcard' : setCard (setInsert e D) = d + 1 := by
            have hrem1 := countP_remove_one (setInsert e D) (noDup_finRange M) (mem_finRange e)
            have hrem2 := countP_remove_one D (noDup_finRange M) (mem_finRange e)
            have hins_e : setInsert e D e = true := by unfold setInsert; rw [beq_self_eq_true]; rfl
            have hcongr : (List.finRange M).countP (fun h => (h != e) && setInsert e D h) =
                (List.finRange M).countP (fun h => (h != e) && D h) := by
              apply countP_congr; intro h _; unfold setInsert
              cases hhe : (h == e) <;> simp [bne, hhe]
            rw [hins_e, hcongr] at hrem1
            rw [hDf] at hrem2
            unfold b2n at hrem1 hrem2; simp at hrem1 hrem2
            unfold d setCard
            omega
          have hgood' : IsGoodDrop (setInsert e D) := ⟨hval', by omega, heq⟩
          have hmax := hD_max (setInsert e D) hgood'
          omega
      have hzub3 := drop_z_weight_state3_ub inst v1 D hvalid hv1_deg
      change dropWeightSum inst v1 D v1 + 4 * (k * inst.bUsed v1) + 4 * (k * b0 inst v1) +
        3 * (k * cv inst v1) + 4 * (k * d) ≤ 4 * (k * L) + 2 * (k * setCard R) at hzub3
      have heta1 : (if 0 < cv inst v1 then 1 else 0) ≤ 1 := by split <;> omega
      have hTLP_1 := mul_TLP_identity k L (inst.bUsed v1) (cv inst v1) (if 0 < cv inst v1 then 1 else 0)
        hk3 hL4 (by omega) heta1
      change L * childTLP inst v1 + _ + _ + _ = _ at hTLP_1
      -- Pure-`Nat` `(M-low)` contradiction helper from `hv1_neg` (used in `q = 4` and `q = 3`)
      have hM_neg_nat :
          2 * (L * L) + 2 * L + 2 * (k * k) + 8 * (k * inst.bUsed v1) + 5 * (k * cv inst v1) <
          10 * (k * L) + 4 * k + L * (2 * inst.bUsed v1 + cv inst v1) +
          L * (if 0 < cv inst v1 then 1 else 0) := by
        have hzub0 := drop_z_weight_ub_general inst v1 setEmpty (fun _ h => by cases h) hv1_deg
        rw [setCard_setEmpty] at hzub0
        have hdv0 : (if v1 == v1 then 0 else 0) = 0 := by split <;> rfl
        rw [hdv0, Nat.mul_zero, Nat.mul_zero, Nat.add_zero] at hzub0
        change stdWeightSum0 inst v1 v1 + _ + _ + _ ≤ _ at hzub0
        have h2kC : 2 * (k * Ctot inst) + 2 * (k * inst.bUsed v1) + 2 * (k * k) ≤ 2 * (k * L) + 4 * k := by
          have h1 : inst.bUsed v1 + Ctot inst + k ≤ L + 2 := by omega
          have h2 := Nat.mul_le_mul_left (2 * k) h1
          have hl : 2 * k * (inst.bUsed v1 + Ctot inst + k) =
              2 * (k * inst.bUsed v1) + 2 * (k * Ctot inst) + 2 * (k * k) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc 2 k (inst.bUsed v1),
                Nat.mul_assoc 2 k (Ctot inst), Nat.mul_assoc 2 k k]
          have hr : 2 * k * (L + 2) = 2 * (k * L) + 4 * k := by
            rw [Nat.mul_add, Nat.mul_assoc 2 k L]; omega
          rw [hl, hr] at h2; omega
        omega
      -- Case split: `R = ∅` vs `R ≠ ∅` (apply Lemma 5.1!)
      cases Nat.eq_zero_or_pos (setCard R) with
      | inl hR0 =>
        have hcore := branchL_state3_R_le_k_core k L (inst.bUsed v1) (cv inst v1)
          (if 0 < cv inst v1 then 1 else 0) (setCard R) (Ctot inst)
          hk hL_lo heta1 (by omega) hbv1_le (by omega)
        omega
      | inr hRpos =>
        have ⟨Bmax, Qi, hR_sub_B, hB_iff, hB_card, hq2_R, hq3_R⟩ :=
          hcoloop inst hk3 hn' v1 D hvalid hrank R hR_undrop
        let q := numParts (meetPart Qi)
        -- `R` nonempty implies `Bmax` nonempty implies `2 ≤ q`!
        have hq_ge2 : 2 ≤ q := by
          have ⟨e0, hRe0⟩ := (setCard_pos_iff R).mp hRpos
          have hBe0 := hR_sub_B e0 hRe0
          have hR_e0 := hR_def e0 hRe0
          cases (hB_iff e0).mp hBe0 with
          | inl hcr =>
            have h2 := (crossesPart_iff_two_le_partsHit _ (meetPart Qi) e0).mp hcr.2
            exact Nat.le_trans h2 (partsHit_le_numParts _ (meetPart Qi) e0)
          | inr hex =>
            rcases hex with ⟨i, hi, _⟩
            unfold isEi at hi; unfold isH0_3 at hR_e0
            cases hk' : inst.kind e0 <;> rw [hk'] at hi hR_e0 <;> dsimp only at hi hR_e0
            · rw [atomEdgeKind_beq_qEdge_iff] at hi; dsimp only at hi; cases hi
            · cases hR_e0.1
            · cases hR_e0.1
            · cases hR_e0.1
        have hE2 := drop_e2_bound_of_Bmax inst v1 D hvalid Bmax Qi
          (fun h hH hcr => (hB_iff h).mpr (Or.inl ⟨hH, hcr⟩)) hB_card hq_ge2
        change dropE2Count inst v1 D (meetPart Qi) + (q - 1) * L ≤ 3 * (k * (q - 1)) + 2 * d + Ctot inst at hE2
        -- Split on `q = 2`, `q = 3`, `q = 4`, `q ≥ 5`!
        cases Nat.lt_or_ge q 5 with
        | inr hq5 =>
          exfalso
          exact branchL_state3_q_ge5_contra k L q d (Ctot inst) (dropE2Count inst v1 D (meetPart Qi))
            hk hL_lo hq5 hd_le_k3 (by omega) hE2
        | inl hq_lt5 =>
          cases Nat.eq_or_lt_of_le (by omega : q ≤ 4) with
          | inl hq4 =>
            exfalso
            rw [hq4] at hE2; simp only [Nat.reduceSub] at hE2
            have h3k : 3 * (k * 3) = 9 * k := by rw [Nat.mul_comm k 3, ← Nat.mul_assoc]
            rw [h3k] at hE2
            exact branchL_state3_q4_contra k L (inst.bUsed v1) (cv inst v1)
              (if 0 < cv inst v1 then 1 else 0) d (Ctot inst) (dropE2Count inst v1 D (meetPart Qi))
              hk hL_lo hL_hi heta1 hd_le_k3 hbv1_le hE2 hM_neg_nat
          | inr hq_lt4 =>
            cases Nat.eq_or_lt_of_le hq_ge2 with
            | inl hq2 =>
              have hR_le_k : setCard R ≤ k := hq2_R hq2.symm
              have hcore := branchL_state3_R_le_k_core k L (inst.bUsed v1) (cv inst v1)
                (if 0 < cv inst v1 then 1 else 0) (setCard R) (Ctot inst)
                hk hL_lo heta1 hR_le_k hbv1_le (by omega)
              omega
            | inr hq_gt2 =>
              have hq3 : q = 3 := by omega
              cases Classical.em (∃ e : Fin M, R e = true ∧
                  ∃ x y : Fin n', dropInc inst v1 D e x = true ∧ dropInc inst v1 D e y = true ∧
                    meetPart Qi v1 ≠ meetPart Qi x ∧ meetPart Qi v1 ≠ meetPart Qi y ∧ meetPart Qi x ≠ meetPart Qi y) with
              | inl h3part =>
                have hR_le_k : setCard R ≤ k := hq3_R hq3 h3part
                have hcore := branchL_state3_R_le_k_core k L (inst.bUsed v1) (cv inst v1)
                  (if 0 < cv inst v1 then 1 else 0) (setCard R) (Ctot inst)
                  hk hL_lo heta1 hR_le_k hbv1_le (by omega)
                omega
              | inr hno3 =>
                have hR_cross : ∀ h, R h = true → crossesPart (dropInc inst v1 D) (meetPart Qi) h = true := by
                  intro h hRh
                  have hBh := hR_sub_B h hRh
                  have hRh_d := hR_def h hRh
                  cases (hB_iff h).mp hBh with
                  | inl hcr => exact hcr.2
                  | inr hex =>
                    rcases hex with ⟨i, hi, _⟩
                    unfold isEi at hi; unfold isH0_3 at hRh_d
                    cases hk' : inst.kind h <;> rw [hk'] at hi hRh_d <;> dsimp only at hi hRh_d
                    · rw [atomEdgeKind_beq_qEdge_iff] at hi; dsimp only at hi; cases hi
                    · cases hRh_d.1
                    · cases hRh_d.1
                    · cases hRh_d.1
                have hR_le_e2 : setCard R ≤ dropE2Count inst v1 D (meetPart Qi) :=
                  card_R_le_e2_of_no_threePart inst v1 D (meetPart Qi) R hR_def hR_cross hno3
                rw [hq3] at hE2; simp only [Nat.reduceSub] at hE2
                have h2k : 3 * (k * 2) = 6 * k := by rw [Nat.mul_comm k 2, ← Nat.mul_assoc]
                rw [h2k] at hE2
                have hcore := branchL_state3_q3_twoPart_core k L (inst.bUsed v1) (cv inst v1)
                  (if 0 < cv inst v1 then 1 else 0) d (setCard R) (Ctot inst)
                  hk hL_lo hL_hi heta1 hd_le_k3 hbv1_le (by omega) (by omega) hM_neg_nat
                omega

/-! ## 4. Concrete Bridges & Unconditional Claim C Assembly (`LowerCase` & `claimC`) -/

private theorem stdWeightSum0_eq_bhStdWeightSum {k L n' M : Nat}
    (inst : ChildAtomInstance k L n' M) (v0 v : Fin n') :
    stdWeightSum0 inst v0 v = bhStdWeightSum inst v := by
  unfold stdWeightSum0 bhStdWeightSum
  apply sumFin_congr_pub; intro h
  unfold childEdgeWeight bhEdgeWeight stdWeightNum bhStdWeightNum isH0_3 isH0Plus isQ
  rw [dropInc_eq_of_not_D inst v0 setEmpty rfl]
  unfold setEmpty
  cases inst.kind h <;> cases inst.inc h v <;> rfl

private theorem bhStdWeightSum_eq_c5_L2_scaled {k L n' M : Nat}
    (inst : ChildAtomInstance k L n' M) (v : Fin n') :
    bhStdWeightSum inst v = c5_L2_scaled k (c5_av inst v) (c5_hv inst v) (inst.totalQ v) := by
  unfold bhStdWeightSum c5_L2_scaled c5_av c5_hv ChildAtomInstance.totalQ
  rw [← listSum_ite_const_pub _ _ (4 * k), ← listSum_ite_const_pub _ _ (2 * k),
      ← listSum_ite_const_pub _ _ k,
      ← sumFin_eq_listSum, ← sumFin_eq_listSum, ← sumFin_eq_listSum,
      ← sumFin_add_pub, ← sumFin_add_pub]
  apply sumFin_congr_pub; intro h
  unfold bhEdgeWeight bhStdWeightNum
  cases inst.kind h <;> cases inst.inc h v <;>
    simp [AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge] <;> omega

private theorem c5_twoL_B_LP_eq_childTLP {k L n' M : Nat}
    (inst : ChildAtomInstance k L n' M) (hk : 3 ≤ k) (hL4 : 4 * k ≤ L) (v : Fin n')
    (hTC : 2 * inst.bUsed v + inst.totalQ v ≤ L - 1) :
    c5_twoL_B_LP k L (c5_eta2 inst v) (inst.bUsed v) (inst.totalQ v) =
      ((L * childTLP inst v : Nat) : Int) := by
  have heta : (if 0 < inst.totalQ v then 1 else 0) ≤ 1 := by split <;> omega
  have hnat := mul_TLP_identity k L (inst.bUsed v) (inst.totalQ v)
    (if 0 < inst.totalQ v then 1 else 0) hk hL4 hTC heta
  change L * childTLP inst v + L * (2 * inst.bUsed v + inst.totalQ v) +
    L * c5_eta2 inst v + 2 * (k * L) = 2 * (L * L) at hnat
  have hcast_mul : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
  have hcast_add : ∀ a b : Nat, ((a + b : Nat) : Int) = (a : Int) + (b : Int) := fun _ _ => rfl
  have hZ : ((L * childTLP inst v : Nat) : Int) +
      (L : Int) * (2 * (inst.bUsed v : Int) + (inst.totalQ v : Int)) +
      (L : Int) * (c5_eta2 inst v : Int) +
      2 * ((k : Int) * (L : Int)) = 2 * ((L : Int) * (L : Int)) := by
    have h1 : (((L * childTLP inst v + L * (2 * inst.bUsed v + inst.totalQ v) +
        L * c5_eta2 inst v + 2 * (k * L) : Nat) : Int)) = ((2 * (L * L) : Nat) : Int) :=
      congrArg Int.ofNat hnat
    simp only [hcast_add, hcast_mul] at h1
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2] at h1
    exact h1
  unfold c5_twoL_B_LP
  have hexp1 : 2 * (L : Int) * ((L : Int) - (k : Int)) =
      2 * ((L : Int) * (L : Int)) - 2 * ((k : Int) * (L : Int)) := by
    rw [Int.mul_sub, Int.mul_assoc 2, Int.mul_assoc 2, Int.mul_comm (L : Int) (k : Int)]
  have hexp2 : (L : Int) * (2 * (inst.bUsed v : Int) + (inst.totalQ v : Int)) =
      2 * (L : Int) * (inst.bUsed v : Int) + (L : Int) * (inst.totalQ v : Int) := by
    rw [Int.mul_add, ← Int.mul_assoc (L : Int) 2, Int.mul_comm (L : Int) 2]
  rw [hexp1]; rw [hexp2] at hZ
  omega

private theorem wok_nat_of_c5_Wok_Q {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hp : LowerCaseParams k L) (hn' : 3 ≤ n') {w : Fin n'} (htw : inst.vertexDeg w = L)
    (hwok : c5_Wok_Q inst w) :
    bhStdWeightSum inst w + 2 * (if L < k * bhCtot inst then k * bhCtot inst - L else 0) ≤
      L * bhTLP inst w := by
  have hint : c5_Wok_int inst w := (c5_Wok_Q_iff_int inst hp.L_pos w).mp hwok
  have hTC := c5_tight_vertex_TC inst hn' w htw
  have hBLP := c5_twoL_B_LP_eq_childTLP inst (by have := hp.hk; omega)
    (by have := hp.four_k_lt_L; omega) w hTC
  have hL2 := bhStdWeightSum_eq_c5_L2_scaled inst w
  unfold c5_Wok_int c5_twoL_M0_at c5_twoL_M0 c5_defStd_twoL at hint
  rw [hBLP, ← hL2] at hint
  have hCeq : c5_Ctot inst = bhCtot inst := rfl
  have hTeq : childTLP inst w = bhTLP inst w := rfl
  rw [hCeq] at hint; rw [hTeq] at hint
  have hcast_mul : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
  cases Nat.lt_or_ge L (k * bhCtot inst) with
  | inl hR2 =>
    have hnot : ¬ (k * bhCtot inst ≤ L) := by omega
    simp only [hnot, ↓reduceIte] at hint
    simp only [hR2, ↓reduceIte]
    have h2kC : 2 * (k : Int) * (bhCtot inst : Int) = 2 * ((k * bhCtot inst : Nat) : Int) := by
      rw [Int.mul_assoc, hcast_mul]
    rw [h2kC] at hint
    omega
  | inr hR1 =>
    have hnot : ¬ (L < k * bhCtot inst) := by omega
    simp only [hR1, ↓reduceIte] at hint
    simp only [hnot, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    omega

private theorem branchL_neg_nat_of_c5_fail {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hp : LowerCaseParams k L) (hn' : 3 ≤ n') (v1 : Fin n') (ht1 : inst.vertexDeg v1 = L)
    (hR2 : L < k * c5_Ctot inst) (hfail : c5_twoL_M_at inst v1 < 0) :
    L * childTLP inst v1 < stdWeightSum0 inst v1 v1 + 2 * (k * Ctot inst - L) := by
  have hTC := c5_tight_vertex_TC inst hn' v1 ht1
  have hBLP := c5_twoL_B_LP_eq_childTLP inst (by have := hp.hk; omega)
    (by have := hp.four_k_lt_L; omega) v1 hTC
  have hL2 : stdWeightSum0 inst v1 v1 = c5_L2_scaled k (c5_av inst v1) (c5_hv inst v1) (inst.totalQ v1) :=
    (stdWeightSum0_eq_bhStdWeightSum inst v1 v1).trans (bhStdWeightSum_eq_c5_L2_scaled inst v1)
  unfold c5_twoL_M_at c5_twoL_M c5_twoL_M0 at hfail
  rw [hBLP, ← hL2] at hfail
  have hCeq : c5_Ctot inst = Ctot inst := rfl
  rw [hCeq] at hfail hR2
  have hcast_mul : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
  have h2kC : 2 * (k : Int) * (Ctot inst : Int) = 2 * ((k * Ctot inst : Nat) : Int) := by
    rw [Int.mul_assoc, hcast_mul]
  rw [h2kC] at hfail
  omega

/-- Concrete instantiation of `SmartDropColoopHyp` from `Kriesell.ClaimCBranchH.smartDropColoop_of_childAtom`. -/
theorem smartDropColoop_proved : SmartDropColoopHyp := by
  intro k L n' M inst hk hn' v1 D hvalid hrank R hR
  exact smartDropColoop_of_childAtom inst hk hn' v1 D
    (fun h hD =>
      ⟨by
        have h3 := (hvalid h hD).1
        unfold isH0_3 at h3
        cases hk' : inst.kind h <;> rw [hk'] at h3 <;> exact h3,
       (hvalid h hD).2⟩)
    hrank R
    (fun e hRe => by
      have ⟨h3, hDf, hv1, hlt⟩ := hR e hRe
      exact ⟨by
        unfold isH0_3 at h3
        cases hk' : inst.kind e <;> rw [hk'] at h3 <;> exact h3,
       hDf, hv1, hlt⟩)

/-- **Unconditional Replacement Section 5 (`child_atom_solver_lower`):**
    Solves every `n' ≥ 3` child atom in the `LowerCase` regime (`26 ≤ k`, odd `L`,
    `124 * k ≤ 25 * L`, `L < 5 * k`) by dispatching `step51_trichotomy` into:
    - `allPass`: direct standard rounding on `M*` (`D = ∅`),
    - `branchH`: unified `2k`-component vertex-deletion solver `child_atom_branchH`,
    - `branchL`: greedy max-`D` smart drop-`v1` solver `child_atom_branchL` + `smartDropColoop_proved`. -/
theorem child_atom_solver_lower (k L : Nat)
    (hk : 26 ≤ k) (hodd : L % 2 = 1) (hge : 124 * k ≤ 25 * L) (hlt : L < 5 * k) :
    ChildAtomSolverHyp k L := by
  intro n' M inst hn'
  have hp : LowerCaseParams k L := ⟨hk, hodd, hge, hlt⟩
  have hk3 : 3 ≤ k := by omega
  have hL4 : 4 * k ≤ L := by omega
  have hLpos : 0 < L := by omega
  have hn0 : 0 < n' := by omega
  cases step51_trichotomy inst hp hn' with
  | allPass hpass =>
    -- Every active tight vertex passes `(W-ok)` on `M*` (`D = ∅`)!
    let v0 : Fin n' := ⟨0, hn0⟩
    have hvalid : IsValidDrop inst v0 setEmpty := fun _ h => by cases h
    have hrank := standard_union_full_rank inst hk3 hL4 hn' v0
    have ⟨y1, y, _, hy_base, hy1_le_z, hy1_le_y, hy_def⟩ :=
      dropMatroidUnion_deficit_and_base inst hk3 hL4 hn' v0 setEmpty hvalid hrank
    apply childAtomSolution_of_dropBase inst hk3 hL4 hn' v0 setEmpty hvalid hrank
      (Vtight inst) y hy_base
      (fun v hv => of_decide_eq_true ((Bool.and_eq_true _ _).mp hv).1)
      (fun v hdeg hvF => by
        have hltF : decide (inst.b2FreeAt v < k - 2) = false := by
          unfold Vtight at hvF; rw [decide_eq_true hdeg, Bool.true_and] at hvF; exact hvF
        unfold b0
        cases Nat.lt_or_ge (inst.b2FreeAt v) (k - 2) with
        | inl hlt' => rw [decide_eq_true hlt'] at hltF; cases hltF
        | inr hge' => omega)
    intro v hvW
    have hdeg : inst.vertexDeg v = L := of_decide_eq_true ((Bool.and_eq_true _ _).mp hvW).1
    have hb0lt : inst.b2FreeAt v < k - 2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hvW).2
    have hwok_nat := wok_nat_of_c5_Wok_Q inst hp hn' hdeg (hpass v ⟨hdeg, hb0lt⟩)
    apply lp_deg_of_nat_margin inst hLpos v0 setEmpty y1 y (dropDeficitNum inst setEmpty)
      hy1_le_z hy1_le_y hy_def v _
    have hdef_eq : dropDeficitNum inst setEmpty =
        if L < k * bhCtot inst then k * bhCtot inst - L else 0 := by
      unfold dropDeficitNum
      rw [setCard_setEmpty, Nat.mul_zero, Nat.mul_zero, Nat.zero_add]
      have hCeq : Ctot inst = bhCtot inst := rfl
      rw [hCeq]
      cases Nat.lt_or_ge L (k * bhCtot inst) with
      | inl hlt' =>
        simp only [hlt', ↓reduceIte]
        exact natMax_eq_right (Nat.zero_le _)
      | inr hge' =>
        have hnot : ¬ (L < k * bhCtot inst) := by omega
        have hsub0 : k * bhCtot inst - L = 0 := by omega
        simp only [hnot, hsub0, ↓reduceIte]
        rfl
    rw [hdef_eq]
    change stdWeightSum0 inst v0 v + _ ≤ L * childTLP inst v
    rw [stdWeightSum0_eq_bhStdWeightSum inst v0 v]
    exact hwok_nat
  | branchH v1 hact _ _ _ halpha hwok _ =>
    -- Unified Branch H (`21 * L ≤ 25 * (2 * b1 + c1)`)!
    exact child_atom_branchH inst hk hodd hge hlt hn' v1 hact.1
      (fun w htw _ hne => wok_nat_of_c5_Wok_Q inst hp hn' htw (hwok w htw hne))
      halpha
  | branchL v1 hR2 hact hfail_int _ halpha _ _ =>
    -- Branch L (`25 * (2 * b1 + c1) < 21 * L`, Route 2 `L < k * Ctot`)!
    have hv1_tight : Vtight inst v1 = true := by
      unfold Vtight; rw [decide_eq_true hact.1, decide_eq_true hact.2]; rfl
    have hv1_neg := branchL_neg_nat_of_c5_fail inst hp hn' v1 hact.1 hR2 hfail_int
    exact child_atom_branchL smartDropColoop_proved inst hk hodd hge hlt hn'
      hR2 v1 hv1_tight hv1_neg halpha

/-- **Unconditional `Kriesell.LowerCase`:** for every `k ≥ 26` with `L_C k < 5 * k`,
    every multigraph with nonempty terminals `S` and `λ_G(S) ≥ L_C k` admits `k` edge-disjoint `S`-Steiner trees. -/
theorem lowerCase : LowerCase := by
  intro k hk hlt5k
  exact steinerPacking_of_solvers k (L_C k) (by omega)
    (by have := L_C_ge k; omega)
    (root_atom_solver k (L_C k) (by omega) (by have := L_C_ge k; omega))
    (child_atom_solver_lower k (L_C k) hk (L_C_odd k) (L_C_ge k) hlt5k)

/-- **Unconditional Claim C (`KriesellPilot.ClaimC_Stmt`):**
    For every `k ≥ 3` and every finite undirected multigraph `G` with nonempty terminal set `S`,
    if `λ_G(S) ≥ L_C k` (the least odd integer `≥ (124/25) k`), then `G` admits `k` pairwise
    edge-disjoint `S`-Steiner trees. -/
theorem claimC : KriesellPilot.ClaimC_Stmt :=
  C_of_B_and_lower claimB lowerCase

end Kriesell
