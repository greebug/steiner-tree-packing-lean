/-
  Kriesell/Lifting.lean
  Case 1 (Quasi-Bipartite Packing, Lemma 5) and Case 2 (Minimal Nontrivial
  Shore Lifting, Lemma 7) for Kriesell Lean Claim A (`k = 2, L = 6`).

  Pure Lean 4 core (`import Kriesell.GraphOps` and `import Kriesell.HyperPacking`):
  ZERO Mathlib imports, ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`.
-/

import Kriesell.GraphOps
import Kriesell.HyperPacking

namespace Kriesell

open KriesellPilot

/-! ## 1. Elementary `listSum`, `Fin (m + n)`, and Partition Helpers -/

private def listSum {α : Type u} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => f a + listSum t f

private theorem listSum_congr {α : Type u} {f g : α → Nat} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → listSum l f = listSum l g
  | [], _ => rfl
  | a :: t, h => by
    simp only [listSum]
    rw [h a (List.Mem.head _), listSum_congr t (fun b hb => h b (List.Mem.tail _ hb))]

private theorem listSum_add {α : Type u} (f g : α → Nat) :
    ∀ l : List α, listSum l (fun a => f a + g a) = listSum l f + listSum l g
  | [] => rfl
  | a :: t => by
    have ih := listSum_add f g t
    simp only [listSum]
    omega

private theorem listSum_le {α : Type u} {f g : α → Nat} :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → listSum l f ≤ listSum l g
  | [], _ => Nat.le_refl 0
  | a :: t, h => by
    have ha := h a (List.Mem.head _)
    have ht := listSum_le t (fun b hb => h b (List.Mem.tail _ hb))
    simp only [listSum]
    omega

private theorem listSum_mul_left {α : Type u} (c : Nat) (f : α → Nat) :
    ∀ l : List α, listSum l (fun a => c * f a) = c * listSum l f
  | [] => by simp [listSum]
  | a :: t => by
    have ih := listSum_mul_left c f t
    simp only [listSum]
    rw [ih, Nat.mul_add]

private theorem listSum_zero {α : Type u} :
    ∀ l : List α, listSum l (fun _ => 0) = 0
  | [] => rfl
  | _ :: t => by simp [listSum, listSum_zero t]

private theorem listSum_b2n {α : Type u} (p : α → Bool) :
    ∀ l : List α, listSum l (fun a => b2n (p a)) = l.countP p
  | [] => rfl
  | a :: t => by
    rw [countP_cons_b2n]
    simp only [listSum]
    rw [listSum_b2n p t]

private theorem listSum_swap {α : Type u} {β : Type v} (f : α → β → Nat) :
    ∀ (l1 : List α) (l2 : List β),
      listSum l1 (fun a => listSum l2 (fun b => f a b)) =
      listSum l2 (fun b => listSum l1 (fun a => f a b))
  | [], l2 => by
    simp only [listSum]
    exact (listSum_zero l2).symm
  | a :: t1, l2 => by
    simp only [listSum]
    rw [listSum_swap f t1 l2, ← listSum_add]

private theorem listSum_map {α : Type u} {β : Type v} (g : α → β) (f : β → Nat) :
    ∀ l : List α, listSum (l.map g) f = listSum l (fun a => f (g a))
  | [] => rfl
  | a :: t => by
    simp only [List.map_cons, listSum]
    rw [listSum_map g f t]

private theorem listSum_finRange_succ_last {k : Nat} (f : Fin (k + 1) → Nat) :
    listSum (List.finRange (k + 1)) f =
      listSum (List.finRange k) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨k, Nat.lt_succ_self k⟩ := by
  induction k with
  | zero =>
    change listSum (List.finRange 1) f = 0 + f ⟨0, Nat.lt_succ_self 0⟩
    rw [List.finRange_succ]
    simp [List.finRange, listSum]
  | succ k ih =>
    rw [List.finRange_succ (n := k + 1)]
    simp only [listSum, listSum_map]
    rw [ih (fun i => f i.succ)]
    rw [List.finRange_succ (n := k)]
    simp only [listSum, listSum_map]
    have h0 : f 0 = f ⟨(0 : Fin (k + 1)).val, Nat.lt_succ_of_lt (0 : Fin (k + 1)).isLt⟩ :=
      congrArg f (Fin.ext rfl)
    have hlast : f (Fin.succ ⟨k, Nat.lt_succ_self k⟩) = f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ :=
      congrArg f (Fin.ext rfl)
    have hmid : listSum (List.finRange k) (fun i => f (Fin.succ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
        listSum (List.finRange k) (fun i => f ⟨(Fin.succ i).val, Nat.lt_succ_of_lt (Fin.succ i).isLt⟩) :=
      listSum_congr (List.finRange k) (fun i _ => congrArg f (Fin.ext rfl))
    rw [h0, hlast, hmid]
    omega

private theorem listSum_finRange_add (m n : Nat) (f : Fin (m + n) → Nat) :
    listSum (List.finRange (m + n)) f =
      listSum (List.finRange m) (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
      listSum (List.finRange n) (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction n with
  | zero =>
    change listSum (List.finRange m) f =
      listSum (List.finRange m) (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m 0)⟩) + 0
    rw [Nat.add_zero]
    exact listSum_congr (List.finRange m) (fun i _ => congrArg f (Fin.ext rfl))
  | succ n ih =>
    have h1 := listSum_finRange_succ_last (k := m + n) f
    have h2 := listSum_finRange_succ_last (k := n) (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)
    change listSum (List.finRange ((m + n) + 1)) f = _
    rw [h1, h2, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    have hm : listSum (List.finRange m) (fun i => f ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n))⟩) =
        listSum (List.finRange m) (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m (n + 1))⟩) :=
      listSum_congr (List.finRange m) (fun i _ => congrArg f (Fin.ext rfl))
    have hn : listSum (List.finRange n) (fun j => f ⟨m + j.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.isLt m)⟩) =
        listSum (List.finRange n) (fun j => f ⟨m + j.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) m⟩) :=
      listSum_congr (List.finRange n) (fun j _ => congrArg f (Fin.ext rfl))
    have hlast : f ⟨m + n, Nat.lt_succ_self (m + n)⟩ = f ⟨m + n, Nat.add_lt_add_left (Nat.lt_succ_self n) m⟩ :=
      congrArg f (Fin.ext rfl)
    rw [hm, hn, hlast]
    omega

private theorem listSum_eq_of_le_and_sum_eq {α : Type u} {f g : α → Nat} :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → listSum l f = listSum l g →
      ∀ a ∈ l, f a = g a
  | [], _, _, _, h => absurd h (by simp)
  | a :: t, hle, hsum, b, hb => by
    have ha := hle a (List.Mem.head _)
    have ht_le : listSum t f ≤ listSum t g := listSum_le t (fun x hx => hle x (List.Mem.tail _ hx))
    simp only [listSum] at hsum
    have ha_eq : f a = g a := by omega
    have ht_eq : listSum t f = listSum t g := by omega
    cases hb with
    | head => exact ha_eq
    | tail _ hb' => exact listSum_eq_of_le_and_sum_eq t (fun x hx => hle x (List.Mem.tail _ hx)) ht_eq b hb'

private theorem listSum_finRange_ite_beq {k : Nat} (a : Fin k) (f : Fin k → Nat) :
    listSum (List.finRange k) (fun i => if i == a then f i else 0) = f a := by
  have h1 : listSum (List.finRange k) (fun i => if i == a then f i else 0) =
      listSum (List.finRange k) (fun i => f a * b2n (i == a)) := by
    apply listSum_congr
    intro i _
    cases h : (i == a)
    · simp [b2n]
    · have heq : i = a := beq_iff_eq.mp h
      subst heq
      simp [b2n]
  rw [h1, listSum_mul_left, listSum_b2n, countP_finRange_beq, Nat.mul_one]

private theorem countP_finRange_beq_and {k : Nat} (a : Fin k) (q : Fin k → Bool) :
    (List.finRange k).countP (fun i => (i == a) && q i) = b2n (q a) := by
  rw [← listSum_b2n]
  have h : listSum (List.finRange k) (fun i => b2n ((i == a) && q i)) =
      listSum (List.finRange k) (fun i => if i == a then b2n (q i) else 0) := by
    apply listSum_congr
    intro i _
    cases (i == a) <;> simp [b2n]
  rw [h, listSum_finRange_ite_beq]

private theorem countP_finRange_pair_and {k : Nat} {a b : Fin k} (hab : a ≠ b) (q : Fin k → Bool) :
    (List.finRange k).countP (fun i => ((i == a) || (i == b)) && q i) =
      b2n (q a) + b2n (q b) := by
  rw [← listSum_b2n]
  have h : listSum (List.finRange k) (fun i => b2n (((i == a) || (i == b)) && q i)) =
      listSum (List.finRange k) (fun i => b2n ((i == a) && q i) + b2n ((i == b) && q i)) := by
    apply listSum_congr
    intro i _
    cases ha : (i == a) <;> cases hb : (i == b)
    · simp [b2n]
    · simp [b2n]
    · simp [b2n]
    · exact absurd ((beq_iff_eq.mp ha).symm.trans (beq_iff_eq.mp hb)) hab
  rw [h, listSum_add, listSum_b2n, listSum_b2n, countP_finRange_beq_and, countP_finRange_beq_and]

private theorem countP_finRange_triple_and {k : Nat} {a b c : Fin k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (q : Fin k → Bool) :
    (List.finRange k).countP (fun i => (((i == a) || (i == b)) || (i == c)) && q i) =
      b2n (q a) + b2n (q b) + b2n (q c) := by
  rw [← listSum_b2n]
  have h : listSum (List.finRange k) (fun i => b2n ((((i == a) || (i == b)) || (i == c)) && q i)) =
      listSum (List.finRange k) (fun i =>
        (b2n ((i == a) && q i) + b2n ((i == b) && q i)) + b2n ((i == c) && q i)) := by
    apply listSum_congr
    intro i _
    cases ha : (i == a) <;> cases hb : (i == b) <;> cases hc : (i == c)
    · simp [b2n]
    · simp [b2n]
    · simp [b2n]
    · exact absurd ((beq_iff_eq.mp hb).symm.trans (beq_iff_eq.mp hc)) hbc
    · simp [b2n]
    · exact absurd ((beq_iff_eq.mp ha).symm.trans (beq_iff_eq.mp hc)) hac
    · exact absurd ((beq_iff_eq.mp ha).symm.trans (beq_iff_eq.mp hb)) hab
    · exact absurd ((beq_iff_eq.mp ha).symm.trans (beq_iff_eq.mp hb)) hab
  rw [h, listSum_add, listSum_add, listSum_b2n, listSum_b2n, listSum_b2n,
      countP_finRange_beq_and, countP_finRange_beq_and, countP_finRange_beq_and]

/-! ### Partition (`numParts`, `crossesPart`) Utilities -/

private def isUsed {k : Nat} (p : Fin k → Fin k) (c : Fin k) : Bool :=
  (List.finRange k).any (fun x => p x == c)

private theorem isUsed_iff {k : Nat} (p : Fin k → Fin k) (c : Fin k) :
    isUsed p c = true ↔ ∃ x : Fin k, p x = c := by
  unfold isUsed
  simp only [List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, mem_finRange x, hx⟩⟩

private theorem isUsed_self {k : Nat} (p : Fin k → Fin k) (x : Fin k) :
    isUsed p (p x) = true :=
  (isUsed_iff p (p x)).mpr ⟨x, rfl⟩

private theorem numParts_eq_setCard {k : Nat} (p : Fin k → Fin k) :
    numParts p = setCard (isUsed p) := rfl

private theorem numParts_pos {k : Nat} (hk : 0 < k) (p : Fin k → Fin k) :
    1 ≤ numParts p := by
  rw [numParts_eq_setCard]
  have hpos : 0 < setCard (isUsed p) :=
    (setCard_pos_iff (isUsed p)).mpr ⟨p ⟨0, hk⟩, isUsed_self p ⟨0, hk⟩⟩
  omega

private theorem numParts_ge_two_iff {k : Nat} (p : Fin k → Fin k) :
    2 ≤ numParts p ↔ ∃ x y : Fin k, p x ≠ p y := by
  rw [numParts_eq_setCard, setCard_ge_two_iff]
  constructor
  · intro ⟨c1, c2, hne, hc1, hc2⟩
    have ⟨x, hx⟩ := (isUsed_iff p c1).mp hc1
    have ⟨y, hy⟩ := (isUsed_iff p c2).mp hc2
    exact ⟨x, y, by rw [hx, hy]; exact hne⟩
  · intro ⟨x, y, hne⟩
    exact ⟨p x, p y, hne, isUsed_self p x, isUsed_self p y⟩

private theorem crossesPart_iff {k M : Nat} (inc : Fin M → Fin k → Bool)
    (p : Fin k → Fin k) (h : Fin M) :
    crossesPart inc p h = true ↔
      ∃ u v : Fin k, inc h u = true ∧ inc h v = true ∧ p u ≠ p v := by
  unfold crossesPart
  simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · intro ⟨u, _, hu, v, _, hv, hne⟩
    refine ⟨u, v, hu, hv, ?_⟩
    intro heq
    rw [heq] at hne
    simp at hne
  · intro ⟨u, v, hu, hv, hne⟩
    exact ⟨u, mem_finRange u, hu, v, mem_finRange v, hv, bne_eq_true_of_ne hne⟩

/-! ## 2. Degree-3 Steiner Vertex Structure & Classification -/

/-- Boolean adjacency predicate: some edge of `G` links `w` and `u`. -/
private def adjLink {n m : Nat} (G : Multigraph n m) (w u : Fin n) : Bool :=
  (List.finRange m).any (fun e => ((G.u e == w) && (G.v e == u)) || ((G.u e == u) && (G.v e == w)))

private theorem adjLink_iff {n m : Nat} (G : Multigraph n m) (w u : Fin n) :
    adjLink G w u = true ↔ ∃ e : Fin m, G.isLink e w u := by
  unfold adjLink Multigraph.isLink
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨e, _, h⟩ => ⟨e, h⟩, fun ⟨e, h⟩ => ⟨e, mem_finRange e, h⟩⟩

private theorem isIncident_of_isLink {n m : Nat} {G : Multigraph n m} {e : Fin m} {w u : Fin n}
    (h : G.isLink e w u) : isIncident G w e = true := by
  unfold isIncident
  cases h with
  | inl h => simp [h.1]
  | inr h => simp [h.2]

private theorem otherEndpoint_eq_of_isLink {n m : Nat} {G : Multigraph n m} {e : Fin m}
    (hloop : G.isLoop e = false) {w u : Fin n} (h : G.isLink e w u) :
    otherEndpoint G w e = u := by
  unfold otherEndpoint
  cases h with
  | inl h => simp [h.1, h.2]
  | inr h =>
    have hne : G.u e ≠ w := by
      intro heq
      unfold Multigraph.isLoop at hloop
      rw [heq, h.2, beq_self_eq_true] at hloop
      cases hloop
    have hb : (G.u e == w) = false := by
      cases hh : (G.u e == w)
      · rfl
      · exact absurd (beq_iff_eq.mp hh) hne
    rw [hb]
    simp [h.1]

private theorem crossesBetween_singleton_compl {n m : Nat} (G : Multigraph n m)
    (A : Fin n → Bool) (w : Fin n) (e : Fin m)
    (hloop : G.isLoop e = false) :
    G.crossesBetween (fun x => x == w) (setCompl A) e =
      (isIncident G w e && !A (otherEndpoint G w e)) := by
  unfold Multigraph.crossesBetween setCompl isIncident otherEndpoint
  cases hu : (G.u e == w)
  · cases hv : (G.v e == w)
    · simp [hu, hv]
    · simp [hu, hv]
  · cases hv : (G.v e == w)
    · simp [hu, hv]
    · exfalso
      unfold Multigraph.isLoop at hloop
      have h1 := beq_iff_eq.mp hu
      have h2 := beq_iff_eq.mp hv
      rw [h1, h2, beq_self_eq_true] at hloop
      cases hloop

/-- Any degree-3 vertex `w` in a loopless graph with 3 distinct neighbors has an explicit triple
of distinct incident edges `(e1, e2, e3)` and pairwise distinct neighbors `(x1, x2, x3)`. -/
private theorem steiner_three_edges {n m : Nat} (G : Multigraph n m)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (w : Fin n) (hdeg : cutDeg G w = 3)
    (hdist : ∀ e1 e2 : Fin m, ∀ x y : Fin n,
      e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y) :
    ∃ (e1 e2 e3 : Fin m) (x1 x2 x3 : Fin n),
      e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      G.isLink e1 w x1 ∧ G.isLink e2 w x2 ∧ G.isLink e3 w x3 ∧
      (∀ e : Fin m, isIncident G w e = true ↔ e = e1 ∨ e = e2 ∨ e = e3) ∧
      (∀ u : Fin n, adjLink G w u = true ↔ u = x1 ∨ u = x2 ∨ u = x3) := by
  have hlen : (incidentEdges G w).length = 3 := by
    rw [incidentEdges_length, ← cutDeg_eq_incDeg_of_loopless hloopless w, hdeg]
  have hnd : NoDup (incidentEdges G w) := noDup_incidentEdges G w
  match heq : incidentEdges G w with
  | [e1, e2, e3] =>
    rw [heq] at hnd
    cases hnd with
    | cons h1 hnd2 =>
      cases hnd2 with
      | cons h2 _ =>
        have h12 : e1 ≠ e2 := fun h => h1 (by simp [h])
        have h13 : e1 ≠ e3 := fun h => h1 (by simp [h])
        have h23 : e2 ≠ e3 := fun h => h2 (by simp [h])
        have hmem_iff : ∀ e : Fin m, isIncident G w e = true ↔ e = e1 ∨ e = e2 ∨ e = e3 := by
          intro e
          rw [← mem_incidentEdges_iff, heq]
          simp
        have hi1 : isIncident G w e1 = true := (hmem_iff e1).mpr (Or.inl rfl)
        have hi2 : isIncident G w e2 = true := (hmem_iff e2).mpr (Or.inr (Or.inl rfl))
        have hi3 : isIncident G w e3 = true := (hmem_iff e3).mpr (Or.inr (Or.inr rfl))
        let x1 := otherEndpoint G w e1
        let x2 := otherEndpoint G w e2
        let x3 := otherEndpoint G w e3
        have hl1 : G.isLink e1 w x1 := isLink_otherEndpoint hi1
        have hl2 : G.isLink e2 w x2 := isLink_otherEndpoint hi2
        have hl3 : G.isLink e3 w x3 := isLink_otherEndpoint hi3
        have hx12 : x1 ≠ x2 := hdist e1 e2 x1 x2 h12 hl1 hl2
        have hx13 : x1 ≠ x3 := hdist e1 e3 x1 x3 h13 hl1 hl3
        have hx23 : x2 ≠ x3 := hdist e2 e3 x2 x3 h23 hl2 hl3
        refine ⟨e1, e2, e3, x1, x2, x3, h12, h13, h23, hx12, hx13, hx23, hl1, hl2, hl3, hmem_iff, ?_⟩
        intro u
        rw [adjLink_iff]
        constructor
        · intro ⟨e, hlu⟩
          have hinc := isIncident_of_isLink hlu
          have hou : otherEndpoint G w e = u := otherEndpoint_eq_of_isLink (hloopless e) hlu
          rcases (hmem_iff e).mp hinc with rfl | rfl | rfl
          · exact Or.inl hou.symm
          · exact Or.inr (Or.inl hou.symm)
          · exact Or.inr (Or.inr hou.symm)
        · intro hu
          rcases hu with rfl | rfl | rfl
          · exact ⟨e1, hl1⟩
          · exact ⟨e2, hl2⟩
          · exact ⟨e3, hl3⟩
  | [] => rw [heq] at hlen; cases hlen
  | [_] => rw [heq] at hlen; cases hlen
  | [_, _] => rw [heq] at hlen; cases hlen
  | _ :: _ :: _ :: _ :: _ => rw [heq] at hlen; cases hlen

/-- Classification of a Steiner vertex `w ∈ A ∩ W` under `hA_indep` and `hA_bdry`:
either Class II (all 3 distinct neighbors lie in `A ∩ S`, no edge crosses `A`)
or Class III (2 distinct neighbors lie in `A ∩ S`, and 1 unique edge crosses `A` to `Aᶜ`). -/
private theorem steiner_classify {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3)
    (hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y)
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (hA_bdry : ∀ w : Fin n, A w = true → S w = false →
      G.crossEdges (fun x => x == w) (setCompl A) ≤ 1)
    (w : Fin n) (hAw : A w = true) (hSw : S w = false) :
    (∃ (e1 e2 e3 : Fin m) (x1 x2 x3 : Fin n),
      e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      G.isLink e1 w x1 ∧ G.isLink e2 w x2 ∧ G.isLink e3 w x3 ∧
      setInter A S x1 = true ∧ setInter A S x2 = true ∧ setInter A S x3 = true ∧
      (∀ e : Fin m, isIncident G w e = true ↔ e = e1 ∨ e = e2 ∨ e = e3) ∧
      (∀ u : Fin n, adjLink G w u = true ↔ u = x1 ∨ u = x2 ∨ u = x3))
    ∨
    (∃ (e1 e2 eB : Fin m) (x1 x2 xB : Fin n),
      e1 ≠ e2 ∧ e1 ≠ eB ∧ e2 ≠ eB ∧
      x1 ≠ x2 ∧ x1 ≠ xB ∧ x2 ≠ xB ∧
      G.isLink e1 w x1 ∧ G.isLink e2 w x2 ∧ G.isLink eB w xB ∧
      setInter A S x1 = true ∧ setInter A S x2 = true ∧ A xB = false ∧
      (∀ e : Fin m, isIncident G w e = true ↔ e = e1 ∨ e = e2 ∨ e = eB) ∧
      (∀ u : Fin n, adjLink G w u = true ↔ u = x1 ∨ u = x2 ∨ u = xB)) := by
  have ⟨e1, e2, e3, x1, x2, x3, h12, h13, h23, hx12, hx13, hx23, hl1, hl2, hl3, hinc, hadj⟩ :=
    steiner_three_edges G hloopless w (hdeg3 w hSw) (hdist w hSw)
  have hS_of_A : ∀ e x, G.isLink e w x → A x = true → setInter A S x = true := by
    intro e x hl hAx
    have hS_or : S (G.u e) = true ∨ S (G.v e) = true := by
      cases hl with
      | inl h => exact hA_indep e (h.1.symm ▸ hAw) (h.2.symm ▸ hAx)
      | inr h => exact hA_indep e (h.1.symm ▸ hAx) (h.2.symm ▸ hAw)
    have hSx : S x = true := by
      cases hl with
      | inl h =>
        rw [h.1, h.2, hSw] at hS_or
        cases hS_or with
        | inl hc => cases hc
        | inr hs => exact hs
      | inr h =>
        rw [h.1, h.2, hSw] at hS_or
        cases hS_or with
        | inl hs => exact hs
        | inr hc => cases hc
    simp [setInter, hAx, hSx]
  have hbdry := hA_bdry w hAw hSw
  have hcross_eq : G.crossEdges (fun x => x == w) (setCompl A) =
      b2n (!A x1) + b2n (!A x2) + b2n (!A x3) := by
    unfold Multigraph.crossEdges
    have hc1 : (List.finRange m).countP (G.crossesBetween (fun x => x == w) (setCompl A)) =
        (List.finRange m).countP (fun e => (((e == e1) || (e == e2)) || (e == e3)) && !A (otherEndpoint G w e)) := by
      apply countP_congr
      intro e _
      rw [crossesBetween_singleton_compl G A w e (hloopless e)]
      cases hi : isIncident G w e
      · have hne : (((e == e1) || (e == e2)) || (e == e3)) = false := by
          cases h1 : (e == e1) <;> cases h2 : (e == e2) <;> cases h3 : (e == e3)
          · rfl
          · have := (hinc e).mpr (Or.inr (Or.inr (beq_iff_eq.mp h3))); rw [hi] at this; cases this
          · have := (hinc e).mpr (Or.inr (Or.inl (beq_iff_eq.mp h2))); rw [hi] at this; cases this
          · have := (hinc e).mpr (Or.inr (Or.inl (beq_iff_eq.mp h2))); rw [hi] at this; cases this
          · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h1)); rw [hi] at this; cases this
          · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h1)); rw [hi] at this; cases this
          · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h1)); rw [hi] at this; cases this
          · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h1)); rw [hi] at this; cases this
        simp [hne]
      · rcases (hinc e).mp hi with rfl | rfl | rfl <;> simp
    rw [hc1, countP_finRange_triple_and h12 h13 h23]
    rw [otherEndpoint_eq_of_isLink (hloopless e1) hl1,
        otherEndpoint_eq_of_isLink (hloopless e2) hl2,
        otherEndpoint_eq_of_isLink (hloopless e3) hl3]
  rw [hcross_eq] at hbdry
  cases hA1 : A x1 <;> cases hA2 : A x2 <;> cases hA3 : A x3
  · simp [b2n, hA1, hA2, hA3] at hbdry
  · simp [b2n, hA1, hA2, hA3] at hbdry
  · simp [b2n, hA1, hA2, hA3] at hbdry
  · -- A x1 = false, A x2 = true, A x3 = true
    right
    refine ⟨e2, e3, e1, x2, x3, x1, h23, h12.symm, h13.symm, hx23, hx12.symm, hx13.symm,
      hl2, hl3, hl1, hS_of_A e2 x2 hl2 hA2, hS_of_A e3 x3 hl3 hA3, hA1, ?_, ?_⟩
    · intro e; rw [hinc e]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
    · intro u; rw [hadj u]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
  · simp [b2n, hA1, hA2, hA3] at hbdry
  · -- A x1 = true, A x2 = false, A x3 = true
    right
    refine ⟨e1, e3, e2, x1, x3, x2, h13, h12, h23.symm, hx13, hx12, hx23.symm,
      hl1, hl3, hl2, hS_of_A e1 x1 hl1 hA1, hS_of_A e3 x3 hl3 hA3, hA2, ?_, ?_⟩
    · intro e; rw [hinc e]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
    · intro u; rw [hadj u]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
  · -- A x1 = true, A x2 = true, A x3 = false
    right
    exact ⟨e1, e2, e3, x1, x2, x3, h12, h13, h23, hx12, hx13, hx23,
      hl1, hl2, hl3, hS_of_A e1 x1 hl1 hA1, hS_of_A e2 x2 hl2 hA2, hA3, hinc, hadj⟩
  · -- A x1 = true, A x2 = true, A x3 = true
    left
    exact ⟨e1, e2, e3, x1, x2, x3, h12, h13, h23, hx12, hx13, hx23,
      hl1, hl2, hl3, hS_of_A e1 x1 hl1 hA1, hS_of_A e2 x2 hl2 hA2, hS_of_A e3 x3 hl3 hA3, hinc, hadj⟩

/-! ## 3. Shore Hypergraph, Partition Lift `X_c(p)`, and Exact Cut-Sum Identity -/

/-- Vertex of `G` corresponding to hypergraph vertex `i : Fin (vertsOf (setInter A S)).length`. -/
private def toVert {n : Nat} (S A : Fin n → Bool)
    (i : Fin (vertsOf (setInter A S)).length) : Fin n :=
  (vertsOf (setInter A S))[i.val]'i.isLt

private theorem toVert_mem_S1 {n : Nat} (S A : Fin n → Bool)
    (i : Fin (vertsOf (setInter A S)).length) :
    setInter A S (toVert S A i) = true :=
  (mem_vertsOf_iff (setInter A S) _).mp (getElem_mem_list (vertsOf (setInter A S)) i.val i.isLt)

private theorem toVert_inj {n : Nat} (S A : Fin n → Bool)
    {i j : Fin (vertsOf (setInter A S)).length}
    (h : toVert S A i = toVert S A j) : i = j :=
  getElem_inj_of_noDup (noDup_vertsOf (setInter A S)) h

/-- Hypergraph vertex index for `v ∈ A ∩ S`. -/
private def toIdx {n : Nat} (S A : Fin n → Bool) (v : Fin n) (hv : setInter A S v = true) :
    Fin (vertsOf (setInter A S)).length :=
  findFin (vertsOf (setInter A S)) v ((mem_vertsOf_iff (setInter A S) v).mpr hv)

private theorem toVert_toIdx {n : Nat} (S A : Fin n → Bool) (v : Fin n)
    (hv : setInter A S v = true) :
    toVert S A (toIdx S A v hv) = v :=
  getElem_findFin _ _ _

private theorem toIdx_toVert {n : Nat} (S A : Fin n → Bool)
    (i : Fin (vertsOf (setInter A S)).length) :
    toIdx S A (toVert S A i) (toVert_mem_S1 S A i) = i :=
  toVert_inj S A (toVert_toIdx S A (toVert S A i) (toVert_mem_S1 S A i))

/-- Shore hypergraph incidence on vertex set `S1 = A ∩ S` and hyperedge index set `Fin (m + n)`. -/
private def shoreInc {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (h : Fin (m + n)) (i : Fin (vertsOf (setInter A S)).length) : Bool :=
  if hlt : h.val < m then
    let e : Fin m := ⟨h.val, hlt⟩
    if setInter A S (G.u e) && setInter A S (G.v e) then
      (G.u e == toVert S A i) || (G.v e == toVert S A i)
    else
      false
  else
    let w : Fin n := ⟨h.val - m, by have := h.isLt; omega⟩
    if A w && !S w then
      adjLink G w (toVert S A i)
    else
      false

/-- Shore hypergraph color restriction on `Fin (m + n)` induced by disjoint boundary edge sets `F1, F2`. -/
private def shoreCls {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (F1 F2 : Fin m → Bool) (h : Fin (m + n)) : EdgeColor :=
  if _ : h.val < m then
    .free
  else
    let w : Fin n := ⟨h.val - m, by have := h.isLt; omega⟩
    if A w && !S w then
      if (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F1 e) then
        .only1
      else if (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F2 e) then
        .only2
      else
        .free
    else
      .free

/-- Lifted shore part `X_c(p) ⊆ A` for color `c` under partition `p` of `S1`. -/
private def partSet {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (c : Fin (vertsOf (setInter A S)).length) (v : Fin n) : Bool :=
  if hv : v ∈ vertsOf (setInter A S) then
    p (findFin (vertsOf (setInter A S)) v hv) == c
  else if A v && !S v then
    if 2 ≤ (List.finRange (vertsOf (setInter A S)).length).countP
        (fun i => adjLink G v (toVert S A i) && (p i == c)) then
      true
    else
      false
  else
    false

private theorem partSet_subset_A {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (c : Fin (vertsOf (setInter A S)).length) (v : Fin n)
    (hv : partSet G S A p c v = true) : A v = true := by
  unfold partSet at hv
  by_cases hmem : v ∈ vertsOf (setInter A S)
  · have hS1 := (mem_vertsOf_iff (setInter A S) v).mp hmem
    exact (Bool.and_eq_true_iff.mp hS1).1
  · simp only [hmem, ↓reduceDIte] at hv
    cases hAw : (A v && !S v)
    · rw [hAw] at hv; simp at hv
    · exact (Bool.and_eq_true_iff.mp hAw).1

private theorem partSet_of_S1 {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (c : Fin (vertsOf (setInter A S)).length) (v : Fin n) (hv : setInter A S v = true) :
    partSet G S A p c v = (p (toIdx S A v hv) == c) := by
  unfold partSet toIdx
  have hmem := (mem_vertsOf_iff (setInter A S) v).mpr hv
  simp only [hmem, ↓reduceDIte]

private theorem partSet_of_toVert {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (c i : Fin (vertsOf (setInter A S)).length) :
    partSet G S A p c (toVert S A i) = (p i == c) := by
  rw [partSet_of_S1 G S A p c (toVert S A i) (toVert_mem_S1 S A i), toIdx_toVert]

private theorem partSet_of_not_A {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (c : Fin (vertsOf (setInter A S)).length) (v : Fin n) (hAv : A v = false) :
    partSet G S A p c v = false := by
  cases hp : partSet G S A p c v
  · rfl
  · have := partSet_subset_A G S A p c v hp
    rw [hAv] at this; cases this

private theorem partSet_of_AW {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (c : Fin (vertsOf (setInter A S)).length) (w : Fin n)
    (hAw : A w = true) (hSw : S w = false) :
    partSet G S A p c w =
      if 2 ≤ (List.finRange (vertsOf (setInter A S)).length).countP
          (fun i => adjLink G w (toVert S A i) && (p i == c)) then true else false := by
  have hnot : w ∉ vertsOf (setInter A S) := fun hm => by
    have := (mem_vertsOf_iff (setInter A S) w).mp hm
    simp [setInter, hSw] at this
  unfold partSet
  simp only [hnot, ↓reduceDIte, hAw, hSw, Bool.not_false, Bool.and_self, ↓reduceIte]

private theorem partSet_false_of_unused {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (c : Fin (vertsOf (setInter A S)).length) (hnu : isUsed p c = false) (v : Fin n) :
    partSet G S A p c v = false := by
  have hne : ∀ i, (p i == c) = false := by
    intro i
    cases h : (p i == c)
    · rfl
    · have := isUsed_self p i
      rw [beq_iff_eq.mp h, hnu] at this
      cases this
  unfold partSet
  by_cases hm : v ∈ vertsOf (setInter A S)
  · simp only [hm, ↓reduceDIte]
    exact hne _
  · simp only [hm, ↓reduceDIte]
    cases hAW : (A v && !S v)
    · simp
    · simp only [↓reduceIte]
      have hz : (List.finRange (vertsOf (setInter A S)).length).countP
          (fun i => adjLink G v (toVert S A i) && (p i == c)) = 0 := by
        apply countP_eq_zero_of_false
        intro i
        simp [hne i]
      rw [hz]
      rfl

private theorem partSet_cutSize_of_unused {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (c : Fin (vertsOf (setInter A S)).length) (hnu : isUsed p c = false) :
    G.cutSize (partSet G S A p c) = 0 := by
  rw [cutSize_congr G (partSet_false_of_unused G S A p c hnu)]
  exact cutSize_eq_zero_of_const G false

private theorem partSet_isTerminalCut {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (hp2 : 2 ≤ numParts p) (c : Fin (vertsOf (setInter A S)).length)
    (hused : isUsed p c = true) :
    IsTerminalCut S (partSet G S A p c) := by
  have ⟨i0, hi0⟩ := (isUsed_iff p c).mp hused
  have ⟨ia, ib, hne⟩ := (numParts_ge_two_iff p).mp hp2
  have ⟨i1, hi1⟩ : ∃ i1, p i1 ≠ c := by
    by_cases h : p ia = c
    · exact ⟨ib, fun hb => hne (h.trans hb.symm)⟩
    · exact ⟨ia, h⟩
  refine ⟨⟨toVert S A i0, (Bool.and_eq_true_iff.mp (toVert_mem_S1 S A i0)).2, ?_⟩,
          ⟨toVert S A i1, (Bool.and_eq_true_iff.mp (toVert_mem_S1 S A i1)).2, ?_⟩⟩
  · rw [partSet_of_toVert, hi0, beq_self_eq_true]
  · rw [partSet_of_toVert]
    cases h : (p i1 == c)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hi1

private theorem partSet_cutSize_ge_of_used {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S 6)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (hp2 : 2 ≤ numParts p) (c : Fin (vertsOf (setInter A S)).length) :
    6 * b2n (isUsed p c) ≤ G.cutSize (partSet G S A p c) := by
  cases hu : isUsed p c
  · simp [b2n]
  · simp only [b2n, ↓reduceIte, Nat.mul_one]
    exact hconn (partSet G S A p c) (partSet_isTerminalCut G S A p hp2 c hu)

/-- Owner predicate for computing per-edge cut contributions across all parts `c : Fin k`. -/
private def HasOwner {k : Nat} (f : Fin k → Bool) : Option (Fin k) → Prop
  | none => ∀ c, f c = false
  | some c0 => ∀ c, f c = (c == c0)

private def ownerContrib {k : Nat} (ou ov : Option (Fin k)) : Nat :=
  match ou, ov with
  | none, none => 0
  | some _, none => 1
  | none, some _ => 1
  | some c1, some c2 => if c1 = c2 then 0 else 2

private theorem edgeContrib_of_owner {k : Nat} {fu fv : Fin k → Bool} {ou ov : Option (Fin k)}
    (hu : HasOwner fu ou) (hv : HasOwner fv ov) :
    listSum (List.finRange k) (fun c => b2n (fu c != fv c)) = ownerContrib ou ov := by
  cases ou with
  | none =>
    cases ov with
    | none =>
      unfold ownerContrib
      have h0 : listSum (List.finRange k) (fun c => b2n (fu c != fv c)) =
          listSum (List.finRange k) (fun _ => 0) :=
        listSum_congr (List.finRange k) (fun c _ => by simp [hu c, hv c, b2n])
      rw [h0, listSum_zero]
    | some c2 =>
      unfold ownerContrib
      have h1 : listSum (List.finRange k) (fun c => b2n (fu c != fv c)) =
          listSum (List.finRange k) (fun c => b2n (c == c2)) :=
        listSum_congr (List.finRange k) (fun c _ => by
          rw [hu c, hv c]; cases (c == c2) <;> rfl)
      rw [h1, listSum_b2n, countP_finRange_beq]
  | some c1 =>
    cases ov with
    | none =>
      unfold ownerContrib
      have h1 : listSum (List.finRange k) (fun c => b2n (fu c != fv c)) =
          listSum (List.finRange k) (fun c => b2n (c == c1)) :=
        listSum_congr (List.finRange k) (fun c _ => by
          rw [hu c, hv c]; cases (c == c1) <;> rfl)
      rw [h1, listSum_b2n, countP_finRange_beq]
    | some c2 =>
      unfold ownerContrib
      by_cases heq : c1 = c2
      · subst heq
        simp only [↓reduceIte]
        have h0 : listSum (List.finRange k) (fun c => b2n (fu c != fv c)) =
            listSum (List.finRange k) (fun _ => 0) :=
          listSum_congr (List.finRange k) (fun c _ => by
            rw [hu c, hv c]; cases (c == c1) <;> rfl)
        rw [h0, listSum_zero]
      · simp only [heq, ↓reduceIte]
        have h2 : listSum (List.finRange k) (fun c => b2n (fu c != fv c)) =
            listSum (List.finRange k) (fun c => b2n (c == c1) + b2n (c == c2)) := by
          apply listSum_congr
          intro c _
          rw [hu c, hv c]
          cases h1 : (c == c1) <;> cases h2 : (c == c2)
          · rfl
          · rfl
          · rfl
          · exact absurd ((beq_iff_eq.mp h1).symm.trans (beq_iff_eq.mp h2)) heq
        rw [h2, listSum_add, listSum_b2n, listSum_b2n, countP_finRange_beq, countP_finRange_beq]

private def edgeContrib {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (e : Fin m) : Nat :=
  listSum (List.finRange (vertsOf (setInter A S)).length)
    (fun c => b2n (G.crosses (partSet G S A p c) e))

private theorem edgeContrib_of_isLink_owner {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    {e : Fin m} {x y : Fin n} (hlink : G.isLink e x y)
    {ox oy : Option (Fin (vertsOf (setInter A S)).length)}
    (hx : HasOwner (fun c => partSet G S A p c x) ox)
    (hy : HasOwner (fun c => partSet G S A p c y) oy) :
    edgeContrib G S A p e = ownerContrib ox oy := by
  unfold edgeContrib
  have hc : listSum (List.finRange (vertsOf (setInter A S)).length)
      (fun c => b2n (G.crosses (partSet G S A p c) e)) =
      listSum (List.finRange (vertsOf (setInter A S)).length)
      (fun c => b2n (partSet G S A p c x != partSet G S A p c y)) :=
    listSum_congr _ (fun c _ => by rw [crosses_of_isLink hlink])
  rw [hc]
  exact edgeContrib_of_owner hx hy

private theorem hasOwner_S1 {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (v : Fin n) (hv : setInter A S v = true) :
    HasOwner (fun c => partSet G S A p c v) (some (p (toIdx S A v hv))) := by
  intro c
  dsimp only
  rw [partSet_of_S1 G S A p c v hv]
  cases h1 : (p (toIdx S A v hv) == c) <;> cases h2 : (c == p (toIdx S A v hv))
  · rfl
  · exact absurd (beq_iff_eq.mp h2).symm (fun heq => by rw [heq, beq_self_eq_true] at h1; cases h1)
  · exact absurd (beq_iff_eq.mp h1).symm (fun heq => by rw [heq, beq_self_eq_true] at h2; cases h2)
  · rfl

private theorem hasOwner_not_A {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (v : Fin n) (hAv : A v = false) :
    HasOwner (fun c => partSet G S A p c v) none :=
  fun c => partSet_of_not_A G S A p c v hAv

/-- Hyperedge weight `w_p(h)` in the exact cut-sum identity `∑_c d_G(X_c(p)) = d_G(A) + ∑_h w_p(h)`. -/
private def shoreWeight {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (h : Fin (m + n)) : Nat :=
  if hlt : h.val < m then
    let e : Fin m := ⟨h.val, hlt⟩
    if setInter A S (G.u e) && setInter A S (G.v e) then
      edgeContrib G S A p e
    else
      0
  else
    let w : Fin n := ⟨h.val - m, by have := h.isLt; omega⟩
    if A w && !S w then
      listSum (List.finRange m) (fun e => if isIncident G w e then edgeContrib G S A p e else 0) -
      listSum (List.finRange m) (fun e => if isIncident G w e then b2n (G.crosses A e) else 0)
    else
      0

/-- Helper: sum over `e : Fin m` filtered by `isIncident G w e` for a 3-edge vertex `w`. -/
private theorem listSum_incident_triple {n m : Nat} (G : Multigraph n m) (w : Fin n)
    {e1 e2 e3 : Fin m} (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (hinc : ∀ e : Fin m, isIncident G w e = true ↔ e = e1 ∨ e = e2 ∨ e = e3)
    (f : Fin m → Nat) :
    listSum (List.finRange m) (fun e => if isIncident G w e then f e else 0) =
      f e1 + f e2 + f e3 := by
  have hc : listSum (List.finRange m) (fun e => if isIncident G w e then f e else 0) =
      listSum (List.finRange m) (fun e =>
        ((if e == e1 then f e else 0) + (if e == e2 then f e else 0)) +
        (if e == e3 then f e else 0)) := by
    apply listSum_congr
    intro e _
    cases hi : isIncident G w e
    · have hne1 : (e == e1) = false := by
        cases h : (e == e1)
        · rfl
        · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h)); rw [hi] at this; cases this
      have hne2 : (e == e2) = false := by
        cases h : (e == e2)
        · rfl
        · have := (hinc e).mpr (Or.inr (Or.inl (beq_iff_eq.mp h))); rw [hi] at this; cases this
      have hne3 : (e == e3) = false := by
        cases h : (e == e3)
        · rfl
        · have := (hinc e).mpr (Or.inr (Or.inr (beq_iff_eq.mp h))); rw [hi] at this; cases this
      simp [hne1, hne2, hne3]
    · rcases (hinc e).mp hi with heq | heq | heq
      · subst heq
        have h2 : (e == e2) = false := by
          cases h : (e == e2)
          · rfl
          · exact absurd (beq_iff_eq.mp h) h12
        have h3 : (e == e3) = false := by
          cases h : (e == e3)
          · rfl
          · exact absurd (beq_iff_eq.mp h) h13
        simp [h2, h3]
      · subst heq
        have h1 : (e == e1) = false := by
          cases h : (e == e1)
          · rfl
          · exact absurd (beq_iff_eq.mp h).symm h12
        have h3 : (e == e3) = false := by
          cases h : (e == e3)
          · rfl
          · exact absurd (beq_iff_eq.mp h) h23
        simp [h1, h3]
      · subst heq
        have h1 : (e == e1) = false := by
          cases h : (e == e1)
          · rfl
          · exact absurd (beq_iff_eq.mp h).symm h13
        have h2 : (e == e2) = false := by
          cases h : (e == e2)
          · rfl
          · exact absurd (beq_iff_eq.mp h).symm h23
        simp [h1, h2]
  rw [hc, listSum_add, listSum_add,
      listSum_finRange_ite_beq, listSum_finRange_ite_beq, listSum_finRange_ite_beq]

private theorem beq_symm_bool {α : Type u} [BEq α] [LawfulBEq α] (a b : α) :
    (a == b) = (b == a) := by
  cases h1 : (a == b) <;> cases h2 : (b == a)
  · rfl
  · exact absurd (beq_iff_eq.mp h2).symm (fun heq => by rw [heq, beq_self_eq_true] at h1; cases h1)
  · exact absurd (beq_iff_eq.mp h1).symm (fun heq => by rw [heq, beq_self_eq_true] at h2; cases h2)
  · rfl

/-- Exact per-vertex cut-contribution analysis for any Steiner vertex `w ∈ A ∩ W`. -/
private theorem steiner_weight_spec {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (F1 F2 : Fin m → Bool)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3)
    (hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y)
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (hA_bdry : ∀ w : Fin n, A w = true → S w = false →
      G.crossEdges (fun x => x == w) (setCompl A) ≤ 1)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (w : Fin n) (hAw : A w = true) (hSw : S w = false) :
    let h : Fin (m + n) := ⟨m + w.val, Nat.add_lt_add_left w.isLt m⟩
    listSum (List.finRange m) (fun e => if isIncident G w e then edgeContrib G S A p e else 0) =
      listSum (List.finRange m) (fun e => if isIncident G w e then b2n (G.crosses A e) else 0) +
      shoreWeight G S A p h ∧
    shoreWeight G S A p h ≤ 3 * b2n (crossesPart (shoreInc G S A) p h) ∧
    (shoreCls G S A F1 F2 h ≠ .free →
      shoreWeight G S A p h = b2n (crossesPart (shoreInc G S A) p h)) := by
  intro h
  have hnotlt : ¬ (h.val < m) := by dsimp [h]; omega
  have hw_eq : (⟨h.val - m, by have := h.isLt; omega⟩ : Fin n) = w := by
    apply Fin.ext; dsimp [h]; omega
  have hinc_h : ∀ i, shoreInc G S A h i = adjLink G w (toVert S A i) := by
    intro i
    unfold shoreInc
    simp only [hnotlt, ↓reduceDIte, hw_eq, hAw, hSw, Bool.not_false, Bool.and_self, ↓reduceIte]
  have hweight_eq : shoreWeight G S A p h =
      listSum (List.finRange m) (fun e => if isIncident G w e then edgeContrib G S A p e else 0) -
      listSum (List.finRange m) (fun e => if isIncident G w e then b2n (G.crosses A e) else 0) := by
    unfold shoreWeight
    simp only [hnotlt, ↓reduceDIte, hw_eq, hAw, hSw, Bool.not_false, Bool.and_self, ↓reduceIte]
  cases steiner_classify G S A hloopless hdeg3 hdist hA_indep hA_bdry w hAw hSw with
  | inl hII =>
    -- Class II: all 3 neighbors x1, x2, x3 ∈ S1
    have ⟨e1, e2, e3, x1, x2, x3, h12, h13, h23, hx12, hx13, hx23, hl1, hl2, hl3, hS1, hS2, hS3, hinc, hadj⟩ := hII
    let i1 := toIdx S A x1 hS1
    let i2 := toIdx S A x2 hS2
    let i3 := toIdx S A x3 hS3
    have hi12 : i1 ≠ i2 := fun heq => hx12 (by simpa [i1, i2, toVert_toIdx] using congrArg (toVert S A) heq)
    have hi13 : i1 ≠ i3 := fun heq => hx13 (by simpa [i1, i3, toVert_toIdx] using congrArg (toVert S A) heq)
    have hi23 : i2 ≠ i3 := fun heq => hx23 (by simpa [i2, i3, toVert_toIdx] using congrArg (toVert S A) heq)
    have hA1 : A x1 = true := (Bool.and_eq_true_iff.mp hS1).1
    have hA2 : A x2 = true := (Bool.and_eq_true_iff.mp hS2).1
    have hA3 : A x3 = true := (Bool.and_eq_true_iff.mp hS3).1
    have hc1 : G.crosses A e1 = false := by rw [crosses_of_isLink hl1, hAw, hA1]; rfl
    have hc2 : G.crosses A e2 = false := by rw [crosses_of_isLink hl2, hAw, hA2]; rfl
    have hc3 : G.crosses A e3 = false := by rw [crosses_of_isLink hl3, hAw, hA3]; rfl
    have hcross_sum : listSum (List.finRange m) (fun e => if isIncident G w e then b2n (G.crosses A e) else 0) = 0 := by
      rw [listSum_incident_triple G w h12 h13 h23 hinc, hc1, hc2, hc3]; rfl
    have hcls_free : shoreCls G S A F1 F2 h = .free := by
      unfold shoreCls
      simp only [hnotlt, ↓reduceDIte, hw_eq, hAw, hSw, Bool.not_false, Bool.and_self, ↓reduceIte]
      have hnone : ∀ (F : Fin m → Bool),
          (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F e) = false := by
        intro F
        cases hq : (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F e)
        · rfl
        · exfalso
          have ⟨e, _, he⟩ := List.any_eq_true.mp hq
          have ⟨he1, _⟩ := Bool.and_eq_true_iff.mp he
          have ⟨hce, hie⟩ := Bool.and_eq_true_iff.mp he1
          rcases (hinc e).mp hie with rfl | rfl | rfl
          · rw [hc1] at hce; cases hce
          · rw [hc2] at hce; cases hce
          · rw [hc3] at hce; cases hce
      rw [hnone F1, hnone F2]; rfl
    have hadj_i : ∀ i, adjLink G w (toVert S A i) = (((i == i1) || (i == i2)) || (i == i3)) := by
      intro i
      cases ha : adjLink G w (toVert S A i)
      · cases h1 : (i == i1) <;> cases h2 : (i == i2) <;> cases h3 : (i == i3)
        · rfl
        · have := (hadj (toVert S A i)).mpr (Or.inr (Or.inr (by rw [beq_iff_eq.mp h3, toVert_toIdx]))); rw [ha] at this; cases this
        · have := (hadj (toVert S A i)).mpr (Or.inr (Or.inl (by rw [beq_iff_eq.mp h2, toVert_toIdx]))); rw [ha] at this; cases this
        · have := (hadj (toVert S A i)).mpr (Or.inr (Or.inl (by rw [beq_iff_eq.mp h2, toVert_toIdx]))); rw [ha] at this; cases this
        · have := (hadj (toVert S A i)).mpr (Or.inl (by rw [beq_iff_eq.mp h1, toVert_toIdx])); rw [ha] at this; cases this
        · have := (hadj (toVert S A i)).mpr (Or.inl (by rw [beq_iff_eq.mp h1, toVert_toIdx])); rw [ha] at this; cases this
        · have := (hadj (toVert S A i)).mpr (Or.inl (by rw [beq_iff_eq.mp h1, toVert_toIdx])); rw [ha] at this; cases this
        · have := (hadj (toVert S A i)).mpr (Or.inl (by rw [beq_iff_eq.mp h1, toVert_toIdx])); rw [ha] at this; cases this
      · rcases (hadj (toVert S A i)).mp ha with h1 | h2 | h3
        · have : i = i1 := toVert_inj S A (h1.trans (toVert_toIdx S A x1 hS1).symm)
          simp [this]
        · have : i = i2 := toVert_inj S A (h2.trans (toVert_toIdx S A x2 hS2).symm)
          simp [this]
        · have : i = i3 := toVert_inj S A (h3.trans (toVert_toIdx S A x3 hS3).symm)
          simp [this]
    have hcount_w : ∀ c, (List.finRange (vertsOf (setInter A S)).length).countP
        (fun i => adjLink G w (toVert S A i) && (p i == c)) =
        b2n (p i1 == c) + b2n (p i2 == c) + b2n (p i3 == c) := by
      intro c
      have hc : (List.finRange (vertsOf (setInter A S)).length).countP
          (fun i => adjLink G w (toVert S A i) && (p i == c)) =
          (List.finRange (vertsOf (setInter A S)).length).countP
          (fun i => (((i == i1) || (i == i2)) || (i == i3)) && (p i == c)) :=
        countP_congr _ (fun i _ => by rw [hadj_i i])
      rw [hc, countP_finRange_triple_and hi12 hi13 hi23]
    have hsum_ec : listSum (List.finRange m) (fun e => if isIncident G w e then edgeContrib G S A p e else 0) =
        edgeContrib G S A p e1 + edgeContrib G S A p e2 + edgeContrib G S A p e3 :=
      listSum_incident_triple G w h12 h13 h23 hinc (edgeContrib G S A p)
    have hox1 : HasOwner (fun c => partSet G S A p c x1) (some (p i1)) := hasOwner_S1 G S A p x1 hS1
    have hox2 : HasOwner (fun c => partSet G S A p c x2) (some (p i2)) := hasOwner_S1 G S A p x2 hS2
    have hox3 : HasOwner (fun c => partSet G S A p c x3) (some (p i3)) := hasOwner_S1 G S A p x3 hS3
    have hinc1 : shoreInc G S A h i1 = true := by rw [hinc_h, hadj_i]; simp
    have hinc2 : shoreInc G S A h i2 = true := by rw [hinc_h, hadj_i]; simp
    have hinc3 : shoreInc G S A h i3 = true := by rw [hinc_h, hadj_i]; simp
    refine ⟨by rw [hweight_eq, hcross_sum]; omega, ?_, fun hc => absurd hcls_free hc⟩
    rw [hweight_eq, hcross_sum, Nat.sub_zero, hsum_ec]
    by_cases hp12 : p i1 = p i2
    · have how : HasOwner (fun c => partSet G S A p c w) (some (p i1)) := by
        intro c; dsimp only
        rw [partSet_of_AW G S A p c w hAw hSw, hcount_w c, hp12, beq_symm_bool c (p i2)]
        cases (p i2 == c) <;> cases (p i3 == c) <;> simp [b2n]
      rw [edgeContrib_of_isLink_owner G S A p hl1 how hox1,
          edgeContrib_of_isLink_owner G S A p hl2 how hox2,
          edgeContrib_of_isLink_owner G S A p hl3 how hox3]
      unfold ownerContrib
      by_cases hp23 : p i2 = p i3
      · simp [hp12, hp23]
      · have hcr : crossesPart (shoreInc G S A) p h = true :=
          (crossesPart_iff _ _ _).mpr ⟨i2, i3, hinc2, hinc3, hp23⟩
        simp [hp12, hp23, hcr, b2n]
    · by_cases hp13 : p i1 = p i3
      · have how : HasOwner (fun c => partSet G S A p c w) (some (p i1)) := by
          intro c; dsimp only
          rw [partSet_of_AW G S A p c w hAw hSw, hcount_w c, hp13, beq_symm_bool c (p i3)]
          cases (p i3 == c) <;> cases (p i2 == c) <;> simp [b2n]
        rw [edgeContrib_of_isLink_owner G S A p hl1 how hox1,
            edgeContrib_of_isLink_owner G S A p hl2 how hox2,
            edgeContrib_of_isLink_owner G S A p hl3 how hox3]
        unfold ownerContrib
        have hcr : crossesPart (shoreInc G S A) p h = true :=
          (crossesPart_iff _ _ _).mpr ⟨i1, i2, hinc1, hinc2, hp12⟩
        simp only [hp13, hcr, b2n, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.mul_one]
        split <;> omega
      · by_cases hp23 : p i2 = p i3
        · have how : HasOwner (fun c => partSet G S A p c w) (some (p i2)) := by
            intro c; dsimp only
            rw [partSet_of_AW G S A p c w hAw hSw, hcount_w c, hp23, beq_symm_bool c (p i3)]
            cases (p i3 == c) <;> cases (p i1 == c) <;> simp [b2n]
          rw [edgeContrib_of_isLink_owner G S A p hl1 how hox1,
              edgeContrib_of_isLink_owner G S A p hl2 how hox2,
              edgeContrib_of_isLink_owner G S A p hl3 how hox3]
          unfold ownerContrib
          have hcr : crossesPart (shoreInc G S A) p h = true :=
            (crossesPart_iff _ _ _).mpr ⟨i1, i2, hinc1, hinc2, hp12⟩
          simp only [hp23, hcr, b2n, ↓reduceIte, Nat.add_zero, Nat.mul_one]
          split <;> omega
        · have how : HasOwner (fun c => partSet G S A p c w) none := by
            intro c; dsimp only
            rw [partSet_of_AW G S A p c w hAw hSw, hcount_w c]
            cases h1 : (p i1 == c) <;> cases h2 : (p i2 == c) <;> cases h3 : (p i3 == c)
            · simp [b2n]
            · simp [b2n]
            · simp [b2n]
            · exact absurd ((beq_iff_eq.mp h2).trans (beq_iff_eq.mp h3).symm) hp23
            · simp [b2n]
            · exact absurd ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h3).symm) hp13
            · exact absurd ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm) hp12
            · exact absurd ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm) hp12
          rw [edgeContrib_of_isLink_owner G S A p hl1 how hox1,
              edgeContrib_of_isLink_owner G S A p hl2 how hox2,
              edgeContrib_of_isLink_owner G S A p hl3 how hox3]
          unfold ownerContrib
          have hcr : crossesPart (shoreInc G S A) p h = true :=
            (crossesPart_iff _ _ _).mpr ⟨i1, i2, hinc1, hinc2, hp12⟩
          simp [hcr, b2n]
  | inr hIII =>
    -- Class III: x1, x2 ∈ S1, xB ∉ A
    have ⟨e1, e2, eB, x1, x2, xB, h12, h1B, h2B, hx12, _, _, hl1, hl2, hlB, hS1, hS2, hAB, hinc, hadj⟩ := hIII
    let i1 := toIdx S A x1 hS1
    let i2 := toIdx S A x2 hS2
    have hi12 : i1 ≠ i2 := fun heq => hx12 (by simpa [i1, i2, toVert_toIdx] using congrArg (toVert S A) heq)
    have hA1 : A x1 = true := (Bool.and_eq_true_iff.mp hS1).1
    have hA2 : A x2 = true := (Bool.and_eq_true_iff.mp hS2).1
    have hc1 : G.crosses A e1 = false := by rw [crosses_of_isLink hl1, hAw, hA1]; rfl
    have hc2 : G.crosses A e2 = false := by rw [crosses_of_isLink hl2, hAw, hA2]; rfl
    have hcB : G.crosses A eB = true := by rw [crosses_of_isLink hlB, hAw, hAB]; rfl
    have hcross_sum : listSum (List.finRange m) (fun e => if isIncident G w e then b2n (G.crosses A e) else 0) = 1 := by
      rw [listSum_incident_triple G w h12 h1B h2B hinc, hc1, hc2, hcB]; rfl
    have hadj_i : ∀ i, adjLink G w (toVert S A i) = ((i == i1) || (i == i2)) := by
      intro i
      cases ha : adjLink G w (toVert S A i)
      · cases h1 : (i == i1) <;> cases h2 : (i == i2)
        · rfl
        · have := (hadj (toVert S A i)).mpr (Or.inr (Or.inl (by rw [beq_iff_eq.mp h2, toVert_toIdx]))); rw [ha] at this; cases this
        · have := (hadj (toVert S A i)).mpr (Or.inl (by rw [beq_iff_eq.mp h1, toVert_toIdx])); rw [ha] at this; cases this
        · have := (hadj (toVert S A i)).mpr (Or.inl (by rw [beq_iff_eq.mp h1, toVert_toIdx])); rw [ha] at this; cases this
      · rcases (hadj (toVert S A i)).mp ha with h1 | h2 | hB
        · have : i = i1 := toVert_inj S A (h1.trans (toVert_toIdx S A x1 hS1).symm)
          simp [this]
        · have : i = i2 := toVert_inj S A (h2.trans (toVert_toIdx S A x2 hS2).symm)
          simp [this]
        · exfalso
          have hAi : A (toVert S A i) = true := (Bool.and_eq_true_iff.mp (toVert_mem_S1 S A i)).1
          rw [hB, hAB] at hAi; cases hAi
    have hcount_w : ∀ c, (List.finRange (vertsOf (setInter A S)).length).countP
        (fun i => adjLink G w (toVert S A i) && (p i == c)) =
        b2n (p i1 == c) + b2n (p i2 == c) := by
      intro c
      have hc : (List.finRange (vertsOf (setInter A S)).length).countP
          (fun i => adjLink G w (toVert S A i) && (p i == c)) =
          (List.finRange (vertsOf (setInter A S)).length).countP
          (fun i => ((i == i1) || (i == i2)) && (p i == c)) :=
        countP_congr _ (fun i _ => by rw [hadj_i i])
      rw [hc, countP_finRange_pair_and hi12]
    have hsum_ec : listSum (List.finRange m) (fun e => if isIncident G w e then edgeContrib G S A p e else 0) =
        edgeContrib G S A p e1 + edgeContrib G S A p e2 + edgeContrib G S A p eB :=
      listSum_incident_triple G w h12 h1B h2B hinc (edgeContrib G S A p)
    have hox1 : HasOwner (fun c => partSet G S A p c x1) (some (p i1)) := hasOwner_S1 G S A p x1 hS1
    have hox2 : HasOwner (fun c => partSet G S A p c x2) (some (p i2)) := hasOwner_S1 G S A p x2 hS2
    have hoxB := hasOwner_not_A G S A p xB hAB
    have hinc1 : shoreInc G S A h i1 = true := by rw [hinc_h, hadj_i]; simp
    have hinc2 : shoreInc G S A h i2 = true := by rw [hinc_h, hadj_i]; simp
    have hcr_iff : crossesPart (shoreInc G S A) p h = true ↔ p i1 ≠ p i2 := by
      rw [crossesPart_iff]
      constructor
      · intro ⟨u, v, hu, hv, hne⟩
        rw [hinc_h, hadj_i] at hu hv
        cases Bool.or_eq_true_iff.mp hu with
        | inl hu1 =>
          have hu1' := beq_iff_eq.mp hu1; subst hu1'
          cases Bool.or_eq_true_iff.mp hv with
          | inl hv1 => exact absurd (beq_iff_eq.mp hv1).symm (fun heq => hne (by rw [heq]))
          | inr hv2 => rw [beq_iff_eq.mp hv2] at hne; exact hne
        | inr hu2 =>
          have hu2' := beq_iff_eq.mp hu2; subst hu2'
          cases Bool.or_eq_true_iff.mp hv with
          | inl hv1 => rw [beq_iff_eq.mp hv1] at hne; exact fun hh => hne hh.symm
          | inr hv2 => exact absurd (beq_iff_eq.mp hv2).symm (fun heq => hne (by rw [heq]))
      · intro hne
        exact ⟨i1, i2, hinc1, hinc2, hne⟩
    have hec_exact : edgeContrib G S A p e1 + edgeContrib G S A p e2 + edgeContrib G S A p eB =
        1 + b2n (crossesPart (shoreInc G S A) p h) := by
      by_cases hp12 : p i1 = p i2
      · have how : HasOwner (fun c => partSet G S A p c w) (some (p i1)) := by
          intro c; dsimp only
          rw [partSet_of_AW G S A p c w hAw hSw, hcount_w c, hp12, beq_symm_bool c (p i2)]
          cases (p i2 == c) <;> simp [b2n]
        rw [edgeContrib_of_isLink_owner G S A p hl1 how hox1,
            edgeContrib_of_isLink_owner G S A p hl2 how hox2,
            edgeContrib_of_isLink_owner G S A p hlB how hoxB]
        unfold ownerContrib
        have hcr_f : crossesPart (shoreInc G S A) p h = false := by
          cases hc : crossesPart (shoreInc G S A) p h
          · rfl
          · exact absurd hp12 (hcr_iff.mp hc)
        simp [hp12, hcr_f, b2n]
      · have how : HasOwner (fun c => partSet G S A p c w) none := by
          intro c; dsimp only
          rw [partSet_of_AW G S A p c w hAw hSw, hcount_w c]
          cases h1 : (p i1 == c) <;> cases h2 : (p i2 == c)
          · simp [b2n]
          · simp [b2n]
          · simp [b2n]
          · exact absurd ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm) hp12
        rw [edgeContrib_of_isLink_owner G S A p hl1 how hox1,
            edgeContrib_of_isLink_owner G S A p hl2 how hox2,
            edgeContrib_of_isLink_owner G S A p hlB how hoxB]
        unfold ownerContrib
        have hcr_t : crossesPart (shoreInc G S A) p h = true := hcr_iff.mpr hp12
        simp [hcr_t, b2n]
    have hweq : shoreWeight G S A p h = b2n (crossesPart (shoreInc G S A) p h) := by
      rw [hweight_eq, hcross_sum, hsum_ec, hec_exact]; omega
    refine ⟨?_, ?_, fun _ => hweq⟩
    · rw [hsum_ec, hcross_sum, hec_exact, hweq]
    · rw [hweq]; omega

/-- Upper bound on `shoreWeight` for EVERY `h : Fin (m + n)`. -/
private theorem shoreWeight_le_three_crosses {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (F1 F2 : Fin m → Bool)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3)
    (hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y)
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (hA_bdry : ∀ w : Fin n, A w = true → S w = false →
      G.crossEdges (fun x => x == w) (setCompl A) ≤ 1)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length)
    (h : Fin (m + n)) :
    shoreWeight G S A p h ≤ 3 * b2n (crossesPart (shoreInc G S A) p h) ∧
    (shoreCls G S A F1 F2 h ≠ .free →
      shoreWeight G S A p h = b2n (crossesPart (shoreInc G S A) p h)) := by
  by_cases hlt : h.val < m
  · have hcls : shoreCls G S A F1 F2 h = .free := by
      unfold shoreCls; simp [hlt]
    refine ⟨?_, fun hc => absurd hcls hc⟩
    unfold shoreWeight
    simp only [hlt, ↓reduceDIte]
    let e : Fin m := ⟨h.val, hlt⟩
    cases hS1 : (setInter A S (G.u e) && setInter A S (G.v e))
    · simp
    · simp only [↓reduceIte]
      have ⟨huS1, hvS1⟩ := Bool.and_eq_true_iff.mp hS1
      let iu := toIdx S A (G.u e) huS1
      let iv := toIdx S A (G.v e) hvS1
      have hou : HasOwner (fun c => partSet G S A p c (G.u e)) (some (p iu)) := hasOwner_S1 G S A p (G.u e) huS1
      have hov : HasOwner (fun c => partSet G S A p c (G.v e)) (some (p iv)) := hasOwner_S1 G S A p (G.v e) hvS1
      rw [edgeContrib_of_isLink_owner G S A p (isLink_self G e) hou hov]
      unfold ownerContrib
      by_cases hpeq : p iu = p iv
      · simp [hpeq]
      · simp only [hpeq, ↓reduceIte]
        have hinc_u : shoreInc G S A h iu = true := by
          unfold shoreInc
          simp only [hlt, ↓reduceDIte]
          change (if setInter A S (G.u e) && setInter A S (G.v e) then
            (G.u e == toVert S A iu) || (G.v e == toVert S A iu) else false) = true
          rw [hS1, toVert_toIdx]; simp
        have hinc_v : shoreInc G S A h iv = true := by
          unfold shoreInc
          simp only [hlt, ↓reduceDIte]
          change (if setInter A S (G.u e) && setInter A S (G.v e) then
            (G.u e == toVert S A iv) || (G.v e == toVert S A iv) else false) = true
          rw [hS1, toVert_toIdx]; simp
        have hcr : crossesPart (shoreInc G S A) p h = true :=
          (crossesPart_iff _ _ _).mpr ⟨iu, iv, hinc_u, hinc_v, hpeq⟩
        simp [hcr, b2n]
  · let w : Fin n := ⟨h.val - m, by have := h.isLt; omega⟩
    have h_eq : h = ⟨m + w.val, Nat.add_lt_add_left w.isLt m⟩ := by
      apply Fin.ext; dsimp [w]; omega
    cases hAw : A w
    · have hw0 : shoreWeight G S A p h = 0 := by
        unfold shoreWeight; simp [hlt, w, hAw]
      have hcls : shoreCls G S A F1 F2 h = .free := by
        unfold shoreCls; simp [hlt, w, hAw]
      rw [hw0]
      exact ⟨Nat.zero_le _, fun hc => absurd hcls hc⟩
    · cases hSw : S w
      · rw [h_eq]
        have hspec := steiner_weight_spec G S A F1 F2 hloopless hdeg3 hdist hA_indep hA_bdry p w hAw hSw
        exact ⟨hspec.2.1, hspec.2.2⟩
      · have hw0 : shoreWeight G S A p h = 0 := by
          unfold shoreWeight; simp [hlt, w, hSw]
        have hcls : shoreCls G S A F1 F2 h = .free := by
          unfold shoreCls; simp [hlt, w, hSw]
        rw [hw0]
        exact ⟨Nat.zero_le _, fun hc => absurd hcls hc⟩

/-- **Exact Cut-Sum Identity** (Steps 4 of Lemma 5 and Step 3 of Lemma 7):
`∑_{c : Fin k} G.cutSize (partSet G S A p c) = G.cutSize A + ∑_{h : Fin (m + n)} shoreWeight G S A p h`. -/
private theorem shore_cut_sum_identity {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3)
    (hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y)
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (hA_bdry : ∀ w : Fin n, A w = true → S w = false →
      G.crossEdges (fun x => x == w) (setCompl A) ≤ 1)
    (p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length) :
    listSum (List.finRange (vertsOf (setInter A S)).length)
      (fun c => G.cutSize (partSet G S A p c)) =
    G.cutSize A + listSum (List.finRange (m + n)) (shoreWeight G S A p) := by
  -- Step 1: Swap outer sum over c and inner sum over e.
  have hswap : listSum (List.finRange (vertsOf (setInter A S)).length)
      (fun c => G.cutSize (partSet G S A p c)) =
      listSum (List.finRange m) (edgeContrib G S A p) := by
    unfold Multigraph.cutSize edgeContrib
    have h1 : listSum (List.finRange (vertsOf (setInter A S)).length)
        (fun c => (List.finRange m).countP (G.crosses (partSet G S A p c))) =
        listSum (List.finRange (vertsOf (setInter A S)).length)
        (fun c => listSum (List.finRange m) (fun e => b2n (G.crosses (partSet G S A p c) e))) :=
      listSum_congr _ (fun c _ => (listSum_b2n _ _).symm)
    rw [h1, listSum_swap]
  rw [hswap, listSum_finRange_add]
  -- Partition Fin m into 3 disjoint classes: ClassI, IncAW, Other.
  let isAW : Fin n → Bool := fun v => A v && !S v
  let isClassI : Fin m → Bool := fun e => setInter A S (G.u e) && setInter A S (G.v e)
  let isIncAW : Fin m → Bool := fun e => isAW (G.u e) || isAW (G.v e)
  let isOther : Fin m → Bool := fun e => !isClassI e && !isIncAW e
  have hsplit_fun : ∀ (f : Fin m → Nat),
      listSum (List.finRange m) f =
        (listSum (List.finRange m) (fun e => if isClassI e then f e else 0) +
         listSum (List.finRange m) (fun e => if isIncAW e then f e else 0)) +
        listSum (List.finRange m) (fun e => if isOther e then f e else 0) := by
    intro f
    rw [← listSum_add, ← listSum_add]
    apply listSum_congr
    intro e _
    cases hc1 : isClassI e
    · cases hc2 : isIncAW e <;> simp [isOther, hc1, hc2]
    · have hc2 : isIncAW e = false := by
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc1
        simp [isIncAW, isAW, (Bool.and_eq_true_iff.mp h1).2, (Bool.and_eq_true_iff.mp h2).2]
      simp [isOther, hc1, hc2]
  -- Double counting over edges incident to A ∩ W (unique w ∈ A ∩ W per such edge by hA_indep).
  have hincAW_double : ∀ (f : Fin m → Nat),
      listSum (List.finRange m) (fun e => if isIncAW e then f e else 0) =
      listSum (List.finRange n) (fun w =>
        if isAW w then listSum (List.finRange m) (fun e => if isIncident G w e then f e else 0) else 0) := by
    intro f
    have h1 : listSum (List.finRange n) (fun w =>
        if isAW w then listSum (List.finRange m) (fun e => if isIncident G w e then f e else 0) else 0) =
        listSum (List.finRange n) (fun w =>
          listSum (List.finRange m) (fun e => if isAW w && isIncident G w e then f e else 0)) := by
      apply listSum_congr
      intro w _
      cases h : isAW w
      · simp [listSum_zero]
      · simp
    rw [h1, listSum_swap]
    apply listSum_congr
    intro e _
    have huniq : ∀ w : Fin n,
        (isAW w && isIncident G w e) =
          (if isAW (G.u e) then (w == G.u e) else if isAW (G.v e) then (w == G.v e) else false) := by
      intro w
      cases hu : isAW (G.u e)
      · cases hv : isAW (G.v e)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hw : isAW w
          · rfl
          · cases hi : isIncident G w e
            · rfl
            · exfalso
              unfold isIncident at hi
              cases Bool.or_eq_true_iff.mp hi with
              | inl h => rw [beq_iff_eq.mp h, hw] at hu; cases hu
              | inr h => rw [beq_iff_eq.mp h, hw] at hv; cases hv
        · simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
          cases hwv : (w == G.v e)
          · cases hw : isAW w
            · rfl
            · cases hi : isIncident G w e
              · rfl
              · exfalso
                unfold isIncident at hi
                cases Bool.or_eq_true_iff.mp hi with
                | inl h => rw [beq_iff_eq.mp h, hw] at hu; cases hu
                | inr h => rw [beq_iff_eq.mp h, beq_self_eq_true] at hwv; cases hwv
          · have heq := beq_iff_eq.mp hwv; subst heq
            simp [hv, isIncident]
      · simp only [↓reduceIte]
        have hv_f : isAW (G.v e) = false := by
          cases hv : isAW (G.v e)
          · rfl
          · exfalso
            have ⟨hAu, hSu⟩ := Bool.and_eq_true_iff.mp hu
            have ⟨hAv, hSv⟩ := Bool.and_eq_true_iff.mp hv
            have hSu' : S (G.u e) = false := by
              cases h : S (G.u e)
              · rfl
              · rw [h] at hSu; cases hSu
            have hSv' : S (G.v e) = false := by
              cases h : S (G.v e)
              · rfl
              · rw [h] at hSv; cases hSv
            cases hA_indep e hAu hAv with
            | inl h => rw [hSu'] at h; cases h
            | inr h => rw [hSv'] at h; cases h
        cases hwu : (w == G.u e)
        · cases hw : isAW w
          · rfl
          · cases hi : isIncident G w e
            · rfl
            · exfalso
              unfold isIncident at hi
              cases Bool.or_eq_true_iff.mp hi with
              | inl h => rw [beq_iff_eq.mp h, beq_self_eq_true] at hwu; cases hwu
              | inr h => rw [beq_iff_eq.mp h, hw] at hv_f; cases hv_f
        · have heq := beq_iff_eq.mp hwu; subst heq
          simp [hu, isIncident]
    have hsum_w : listSum (List.finRange n) (fun w => if isAW w && isIncident G w e then f e else 0) =
        listSum (List.finRange n) (fun w =>
          if (if isAW (G.u e) then (w == G.u e) else if isAW (G.v e) then (w == G.v e) else false)
          then f e else 0) :=
      listSum_congr _ (fun w _ => by rw [huniq w])
    rw [hsum_w]
    cases hu : isAW (G.u e)
    · cases hv : isAW (G.v e)
      · simp [isIncAW, hu, hv, listSum_zero]
      · simp only [isIncAW, hu, hv, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact (listSum_finRange_ite_beq (G.v e) (fun _ => f e)).symm
    · simp only [isIncAW, hu, Bool.true_or, ↓reduceIte]
      exact (listSum_finRange_ite_beq (G.u e) (fun _ => f e)).symm
  -- Evaluate the 3 pieces of `edgeContrib` vs `G.crosses A` + `shoreWeight`.
  have hpiece1_ec : listSum (List.finRange m) (fun e => if isClassI e then edgeContrib G S A p e else 0) =
      listSum (List.finRange m) (fun i => shoreWeight G S A p ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) := by
    apply listSum_congr
    intro e _
    unfold shoreWeight
    simp only [e.isLt, ↓reduceDIte, isClassI]
  have hpiece1_cut : listSum (List.finRange m) (fun e => if isClassI e then b2n (G.crosses A e) else 0) = 0 := by
    have h0 : listSum (List.finRange m) (fun e => if isClassI e then b2n (G.crosses A e) else 0) =
        listSum (List.finRange m) (fun _ => 0) := by
      apply listSum_congr
      intro e _
      cases h : isClassI e
      · rfl
      · have ⟨hu, hv⟩ := Bool.and_eq_true_iff.mp h
        have hAu := (Bool.and_eq_true_iff.mp hu).1
        have hAv := (Bool.and_eq_true_iff.mp hv).1
        simp [Multigraph.crosses, hAu, hAv, b2n]
    rw [h0, listSum_zero]
  have hpiece2 : listSum (List.finRange m) (fun e => if isIncAW e then edgeContrib G S A p e else 0) =
      listSum (List.finRange m) (fun e => if isIncAW e then b2n (G.crosses A e) else 0) +
      listSum (List.finRange n) (fun w => shoreWeight G S A p ⟨m + w.val, Nat.add_lt_add_left w.isLt m⟩) := by
    rw [hincAW_double (edgeContrib G S A p), hincAW_double (fun e => b2n (G.crosses A e)), ← listSum_add]
    apply listSum_congr
    intro w _
    cases hAw : A w
    · have hnotlt : ¬ (m + w.val < m) := by omega
      have hweq : (⟨(m + w.val) - m, by have := w.isLt; omega⟩ : Fin n) = w := by
        apply Fin.ext; dsimp only; omega
      unfold shoreWeight
      simp only [isAW, hAw, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotlt, ↓reduceDIte, hweq]
    · cases hSw : S w
      · simp only [isAW, hAw, hSw, Bool.not_false, Bool.and_self, ↓reduceIte]
        exact (steiner_weight_spec G S A (fun _ => false) (fun _ => false)
          hloopless hdeg3 hdist hA_indep hA_bdry p w hAw hSw).1
      · have hnotlt : ¬ (m + w.val < m) := by omega
        have hweq : (⟨(m + w.val) - m, by have := w.isLt; omega⟩ : Fin n) = w := by
          apply Fin.ext; dsimp only; omega
        unfold shoreWeight
        simp only [isAW, hAw, hSw, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          hnotlt, ↓reduceDIte, hweq]
  have hpiece3 : listSum (List.finRange m) (fun e => if isOther e then edgeContrib G S A p e else 0) =
      listSum (List.finRange m) (fun e => if isOther e then b2n (G.crosses A e) else 0) := by
    apply listSum_congr
    intro e _
    cases ho : isOther e
    · rfl
    · simp only [↓reduceIte]
      have ⟨hnc1, hnc2⟩ := Bool.and_eq_true_iff.mp ho
      have hni1 : isClassI e = false := by
        cases h : isClassI e
        · rfl
        · rw [h] at hnc1; cases hnc1
      have hni2 : isIncAW e = false := by
        cases h : isIncAW e
        · rfl
        · rw [h] at hnc2; cases hnc2
      have hu_nAW : isAW (G.u e) = false := by
        cases h : isAW (G.u e)
        · rfl
        · dsimp only [isIncAW] at hni2; rw [h] at hni2; cases hni2
      have hv_nAW : isAW (G.v e) = false := by
        cases h : isAW (G.v e)
        · rfl
        · dsimp only [isIncAW] at hni2; rw [h, Bool.or_true] at hni2; cases hni2
      cases hAu : A (G.u e)
      · cases hAv : A (G.v e)
        · -- both outside A
          rw [edgeContrib_of_isLink_owner G S A p (isLink_self G e)
                (hasOwner_not_A G S A p (G.u e) hAu) (hasOwner_not_A G S A p (G.v e) hAv)]
          simp [ownerContrib, Multigraph.crosses, hAu, hAv, b2n]
        · -- u outside A, v in A (hence in S1 since not in AW)
          have hSv : S (G.v e) = true := by
            cases h : S (G.v e)
            · simp [isAW, hAv, h] at hv_nAW
            · rfl
          have hvS1 : setInter A S (G.v e) = true := by simp [setInter, hAv, hSv]
          rw [edgeContrib_of_isLink_owner G S A p (isLink_self G e)
                (hasOwner_not_A G S A p (G.u e) hAu) (hasOwner_S1 G S A p (G.v e) hvS1)]
          simp [ownerContrib, Multigraph.crosses, hAu, hAv, b2n]
      · cases hAv : A (G.v e)
        · -- u in A (hence in S1), v outside A
          have hSu : S (G.u e) = true := by
            cases h : S (G.u e)
            · simp [isAW, hAu, h] at hu_nAW
            · rfl
          have huS1 : setInter A S (G.u e) = true := by simp [setInter, hAu, hSu]
          rw [edgeContrib_of_isLink_owner G S A p (isLink_self G e)
                (hasOwner_S1 G S A p (G.u e) huS1) (hasOwner_not_A G S A p (G.v e) hAv)]
          simp [ownerContrib, Multigraph.crosses, hAu, hAv, b2n]
        · -- both in A and neither in AW => both in S1 => contradicts hni1!
          exfalso
          have hSu : S (G.u e) = true := by
            cases h : S (G.u e)
            · simp [isAW, hAu, h] at hu_nAW
            · rfl
          have hSv : S (G.v e) = true := by
            cases h : S (G.v e)
            · simp [isAW, hAv, h] at hv_nAW
            · rfl
          simp [isClassI, setInter, hAu, hAv, hSu, hSv] at hni1
  have hcutA : G.cutSize A = listSum (List.finRange m) (fun e => b2n (G.crosses A e)) :=
    (listSum_b2n (G.crosses A) (List.finRange m)).symm
  rw [hsplit_fun (edgeContrib G S A p), hcutA, hsplit_fun (fun e => b2n (G.crosses A e)),
      hpiece1_ec, hpiece1_cut, hpiece2, hpiece3]
  omega

/-! ## 4. Trimmed Hypergraph Spanning Tree → Subgraph Lifting -/

private def usesClassI {n m k : Nat} (T : List (Fin (m + n) × Fin k × Fin k)) (e : Fin m) : Bool :=
  T.any (fun t => t.1.val == e.val)

private def usesSteiner {n m k : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (T : List (Fin (m + n) × Fin k × Fin k)) (F : Fin m → Bool) (w : Fin n) : Bool :=
  (A w && !S w) &&
  (T.any (fun t => t.1.val == m + w.val) ||
   (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F e))

private theorem usesSteiner_mem_AW {n m k : Nat} {G : Multigraph n m} {S A : Fin n → Bool}
    {T : List (Fin (m + n) × Fin k × Fin k)} {F : Fin m → Bool} {w : Fin n}
    (h : usesSteiner G S A T F w = true) : A w = true ∧ S w = false := by
  unfold usesSteiner at h
  have ⟨hAW, _⟩ := Bool.and_eq_true_iff.mp h
  have ⟨hAw, hSw⟩ := Bool.and_eq_true_iff.mp hAW
  exact ⟨hAw, by cases hh : S w <;> simp_all⟩

/-- Convert a trimmed spanning tree `T` on `S1 = A ∩ S` (together with boundary edge set `F`)
into a connected subgraph of `G[A]` spanning `S1 ∪ V_A(F)`. -/
private def trimmedToSubgraph {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (T : List (Fin (m + n) × Fin (vertsOf (setInter A S)).length × Fin (vertsOf (setInter A S)).length))
    (F : Fin m → Bool) : Subgraph G where
  verts := fun v => setInter A S v || usesSteiner G S A T F v
  edges := fun e =>
    (setInter A S (G.u e) && setInter A S (G.v e) && usesClassI T e) ||
    (A (G.u e) && A (G.v e) && (usesSteiner G S A T F (G.u e) || usesSteiner G S A T F (G.v e)))
  u_mem := fun e he => by
    cases Bool.or_eq_true_iff.mp he with
    | inl h1 =>
      have ⟨hS1, _⟩ := Bool.and_eq_true_iff.mp h1
      simp [(Bool.and_eq_true_iff.mp hS1).1]
    | inr h2 =>
      have ⟨hAuv, hst⟩ := Bool.and_eq_true_iff.mp h2
      have ⟨hAu, hAv⟩ := Bool.and_eq_true_iff.mp hAuv
      cases Bool.or_eq_true_iff.mp hst with
      | inl hu => simp [hu]
      | inr hv =>
        have hSv_f := (usesSteiner_mem_AW hv).2
        have hSu : S (G.u e) = true := by
          cases hA_indep e hAu hAv with
          | inl h => exact h
          | inr h => rw [hSv_f] at h; cases h
        simp [setInter, hAu, hSu]
  v_mem := fun e he => by
    cases Bool.or_eq_true_iff.mp he with
    | inl h1 =>
      have ⟨hS1, _⟩ := Bool.and_eq_true_iff.mp h1
      simp [(Bool.and_eq_true_iff.mp hS1).2]
    | inr h2 =>
      have ⟨hAuv, hst⟩ := Bool.and_eq_true_iff.mp h2
      have ⟨hAu, hAv⟩ := Bool.and_eq_true_iff.mp hAuv
      cases Bool.or_eq_true_iff.mp hst with
      | inl hu =>
        have hSu_f := (usesSteiner_mem_AW hu).2
        have hSv : S (G.v e) = true := by
          cases hA_indep e hAu hAv with
          | inl h => rw [hSu_f] at h; cases h
          | inr h => exact h
        simp [setInter, hAv, hSv]
      | inr hv => simp [hv]

private theorem trimmedToSubgraph_verts_subset_A {n m : Nat} {G : Multigraph n m} {S A : Fin n → Bool}
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (T : List (Fin (m + n) × Fin (vertsOf (setInter A S)).length × Fin (vertsOf (setInter A S)).length))
    (F : Fin m → Bool) (v : Fin n)
    (hv : (trimmedToSubgraph G S A hA_indep T F).verts v = true) : A v = true := by
  unfold trimmedToSubgraph at hv
  cases Bool.or_eq_true_iff.mp hv with
  | inl h => exact (Bool.and_eq_true_iff.mp h).1
  | inr h => exact (usesSteiner_mem_AW h).1

private theorem trimmedToSubgraph_edges_subset_A {n m : Nat} {G : Multigraph n m} {S A : Fin n → Bool}
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (T : List (Fin (m + n) × Fin (vertsOf (setInter A S)).length × Fin (vertsOf (setInter A S)).length))
    (F : Fin m → Bool) (e : Fin m)
    (he : (trimmedToSubgraph G S A hA_indep T F).edges e = true) :
    A (G.u e) = true ∧ A (G.v e) = true := by
  unfold trimmedToSubgraph at he
  cases Bool.or_eq_true_iff.mp he with
  | inl h1 =>
    have ⟨hS1, _⟩ := Bool.and_eq_true_iff.mp h1
    have ⟨hu, hv⟩ := Bool.and_eq_true_iff.mp hS1
    exact ⟨(Bool.and_eq_true_iff.mp hu).1, (Bool.and_eq_true_iff.mp hv).1⟩
  | inr h2 =>
    exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h2).1

private theorem trimmedToSubgraph_spans_S1 {n m : Nat} {G : Multigraph n m} {S A : Fin n → Bool}
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (T : List (Fin (m + n) × Fin (vertsOf (setInter A S)).length × Fin (vertsOf (setInter A S)).length))
    (F : Fin m → Bool) (v : Fin n) (hv : setInter A S v = true) :
    (trimmedToSubgraph G S A hA_indep T F).verts v = true := by
  simp [trimmedToSubgraph, hv]

private theorem trimmedToSubgraph_spans_VA {n m : Nat} {G : Multigraph n m} {S A : Fin n → Bool}
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (T : List (Fin (m + n) × Fin (vertsOf (setInter A S)).length × Fin (vertsOf (setInter A S)).length))
    (F : Fin m → Bool) {e : Fin m} (hcross : G.crosses A e = true) (hFe : F e = true)
    {v : Fin n} (hAv : A v = true) (hinc : isIncident G v e = true) :
    (trimmedToSubgraph G S A hA_indep T F).verts v = true := by
  cases hSv : S v
  · unfold trimmedToSubgraph
    apply Bool.or_eq_true_iff.mpr; right
    unfold usesSteiner
    simp only [hAv, hSv, Bool.not_false, Bool.and_self, Bool.true_and]
    apply Bool.or_eq_true_iff.mpr; right
    exact List.any_eq_true.mpr ⟨e, mem_finRange e, by simp [hcross, hinc, hFe]⟩
  · exact trimmedToSubgraph_spans_S1 hA_indep T F v (by simp [setInter, hAv, hSv])

private theorem trimmedToSubgraph_connected {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hk : 0 < (vertsOf (setInter A S)).length)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3)
    (hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y)
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (hA_bdry : ∀ w : Fin n, A w = true → S w = false →
      G.crossEdges (fun x => x == w) (setCompl A) ≤ 1)
    (T : List (Fin (m + n) × Fin (vertsOf (setInter A S)).length × Fin (vertsOf (setInter A S)).length))
    (F : Fin m → Bool)
    (hT_inc : ∀ t ∈ T, shoreInc G S A t.1 t.2.1 = true ∧ shoreInc G S A t.1 t.2.2 = true ∧ t.2.1 ≠ t.2.2)
    (hT_conn : TrimConnected T) :
    (trimmedToSubgraph G S A hA_indep T F).IsConnected := by
  let J := trimmedToSubgraph G S A hA_indep T F
  have hS1_v : ∀ i, J.verts (toVert S A i) = true :=
    fun i => trimmedToSubgraph_spans_S1 hA_indep T F (toVert S A i) (toVert_mem_S1 S A i)
  -- Step 1: Each trimmed edge in `T` lifts to a walk in `J` between its endpoints.
  have hstep_walk : ∀ t ∈ T, Nonempty (Walk J (toVert S A t.2.1) (toVert S A t.2.2)) := by
    intro t ht
    have ⟨hinc1, hinc2, hne12⟩ := hT_inc t ht
    by_cases hlt : t.1.val < m
    · let e : Fin m := ⟨t.1.val, hlt⟩
      unfold shoreInc at hinc1 hinc2
      simp only [hlt, ↓reduceDIte] at hinc1 hinc2
      cases hS1e : (setInter A S (G.u e) && setInter A S (G.v e))
      · simp [e, hS1e] at hinc1
      · simp only [e, hS1e, ↓reduceIte] at hinc1 hinc2
        have hv_ne : toVert S A t.2.1 ≠ toVert S A t.2.2 :=
          fun heq => hne12 (toVert_inj S A heq)
        have hlink_e : G.isLink e (toVert S A t.2.1) (toVert S A t.2.2) := by
          cases Bool.or_eq_true_iff.mp hinc1 with
          | inl hu1 =>
            have h1 := beq_iff_eq.mp hu1
            cases Bool.or_eq_true_iff.mp hinc2 with
            | inl hu2 => exact absurd (h1.symm.trans (beq_iff_eq.mp hu2)) hv_ne
            | inr hv2 => exact Or.inl ⟨h1, beq_iff_eq.mp hv2⟩
          | inr hv1 =>
            have h1 := beq_iff_eq.mp hv1
            cases Bool.or_eq_true_iff.mp hinc2 with
            | inl hu2 => exact Or.inr ⟨beq_iff_eq.mp hu2, h1⟩
            | inr hv2 => exact absurd (h1.symm.trans (beq_iff_eq.mp hv2)) hv_ne
        have he_J : J.edges e = true := by
          unfold J trimmedToSubgraph
          apply Bool.or_eq_true_iff.mpr; left
          have huse : usesClassI T e = true :=
            List.any_eq_true.mpr ⟨t, ht, by simp [e]⟩
          simp [hS1e, huse]
        exact ⟨Walk.cons e he_J hlink_e (.nil (hS1_v t.2.2))⟩
    · let w : Fin n := ⟨t.1.val - m, by have := t.1.isLt; omega⟩
      unfold shoreInc at hinc1 hinc2
      simp only [hlt, ↓reduceDIte] at hinc1 hinc2
      cases hAW : (A w && !S w)
      · simp [w, hAW] at hinc1
      · simp only [w, hAW, ↓reduceIte] at hinc1 hinc2
        have ⟨e1, hl1⟩ := (adjLink_iff G w (toVert S A t.2.1)).mp hinc1
        have ⟨e2, hl2⟩ := (adjLink_iff G w (toVert S A t.2.2)).mp hinc2
        have hAw : A w = true := (Bool.and_eq_true_iff.mp hAW).1
        have hst_w : usesSteiner G S A T F w = true := by
          unfold usesSteiner
          simp only [hAW, Bool.true_and]
          apply Bool.or_eq_true_iff.mpr; left
          exact List.any_eq_true.mpr ⟨t, ht, by
            have heq : t.1.val = m + w.val := by dsimp [w]; omega
            simp [heq]⟩
        have hedge_of_link : ∀ {e : Fin m} {x : Fin n},
            G.isLink e w x → A x = true → J.edges e = true := by
          intro e x hl hAx
          unfold J trimmedToSubgraph
          apply Bool.or_eq_true_iff.mpr; right
          cases hl with
          | inl h => rw [h.1, h.2]; simp [hAw, hAx, hst_w]
          | inr h => rw [h.1, h.2]; simp [hAw, hAx, hst_w]
        have he1_J : J.edges e1 = true :=
          hedge_of_link hl1 (Bool.and_eq_true_iff.mp (toVert_mem_S1 S A t.2.1)).1
        have he2_J : J.edges e2 = true :=
          hedge_of_link hl2 (Bool.and_eq_true_iff.mp (toVert_mem_S1 S A t.2.2)).1
        exact ⟨Walk.cons e1 he1_J (isLink_symm hl1)
          (Walk.cons e2 he2_J hl2 (.nil (hS1_v t.2.2)))⟩
  -- Step 2: Lift `TrimReach T a b` to a walk in `J`.
  have hreach_walk : ∀ {a b}, TrimReach T a b → Nonempty (Walk J (toVert S A a) (toVert S A b)) := by
    intro a b hr
    induction hr with
    | refl x => exact ⟨Walk.nil (hS1_v x)⟩
    | step t ht hlink _ ih =>
      have ⟨wstep⟩ := hstep_walk t ht
      have ⟨wrest⟩ := ih
      cases hlink with
      | inl h =>
        rcases h with ⟨rfl, rfl⟩
        exact ⟨wstep.append wrest⟩
      | inr h =>
        rcases h with ⟨rfl, rfl⟩
        exact ⟨wstep.reverse.append wrest⟩
  -- Step 3: Every vertex in `J` connects to some vertex in `S1`.
  have hto_S1 : ∀ v, J.verts v = true → ∃ i, Nonempty (Walk J v (toVert S A i)) := by
    intro v hv
    have hv' := hv
    unfold J trimmedToSubgraph at hv'
    cases Bool.or_eq_true_iff.mp hv' with
    | inl hS1 =>
      exact ⟨toIdx S A v hS1, ⟨(toVert_toIdx S A v hS1).symm ▸ Walk.nil hv⟩⟩
    | inr hst =>
      have ⟨hAv, hSv⟩ := usesSteiner_mem_AW hst
      have ⟨e1, x1, hl1, hS1x⟩ : ∃ (e1 : Fin m) (x1 : Fin n), G.isLink e1 v x1 ∧ setInter A S x1 = true := by
        cases steiner_classify G S A hloopless hdeg3 hdist hA_indep hA_bdry v hAv hSv with
        | inl hII =>
          have ⟨e1, _, _, x1, _, _, _, _, _, _, _, _, hl1, _, _, hS1x, _⟩ := hII
          exact ⟨e1, x1, hl1, hS1x⟩
        | inr hIII =>
          have ⟨e1, _, _, x1, _, _, _, _, _, _, _, _, hl1, _, _, hS1x, _⟩ := hIII
          exact ⟨e1, x1, hl1, hS1x⟩
      have hAx1 : A x1 = true := (Bool.and_eq_true_iff.mp hS1x).1
      have he1_J : J.edges e1 = true := by
        unfold J trimmedToSubgraph
        apply Bool.or_eq_true_iff.mpr; right
        cases hl1 with
        | inl h => rw [h.1, h.2]; simp [hAv, hAx1, hst]
        | inr h => rw [h.1, h.2]; simp [hAv, hAx1, hst]
      let ix := toIdx S A x1 hS1x
      have hxeq : toVert S A ix = x1 := toVert_toIdx S A x1 hS1x
      exact ⟨ix, ⟨hxeq.symm ▸ Walk.cons e1 he1_J hl1 (.nil (trimmedToSubgraph_spans_S1 hA_indep T F x1 hS1x))⟩⟩
  refine ⟨⟨toVert S A ⟨0, hk⟩, hS1_v ⟨0, hk⟩⟩, ?_⟩
  intro x y hx hy
  have ⟨ix, ⟨wx⟩⟩ := hto_S1 x hx
  have ⟨iy, ⟨wy⟩⟩ := hto_S1 y hy
  have ⟨wxy⟩ := hreach_walk (hT_conn ix iy)
  exact ⟨wx.append (wxy.append wy.reverse)⟩

private theorem steiner_unique_cross_edge {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3)
    (hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y)
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (hA_bdry : ∀ w : Fin n, A w = true → S w = false →
      G.crossEdges (fun x => x == w) (setCompl A) ≤ 1)
    {w : Fin n} (hAw : A w = true) (hSw : S w = false)
    {e1 e2 : Fin m}
    (hc1 : G.crosses A e1 = true) (hi1 : isIncident G w e1 = true)
    (hc2 : G.crosses A e2 = true) (hi2 : isIncident G w e2 = true) :
    e1 = e2 := by
  cases steiner_classify G S A hloopless hdeg3 hdist hA_indep hA_bdry w hAw hSw with
  | inl hII =>
    have ⟨ea, eb, ec, xa, xb, xc, _, _, _, _, _, _, hla, hlb, hlc, hSa, hSb, hSc, hinc, _⟩ := hII
    exfalso
    rcases (hinc e1).mp hi1 with rfl | rfl | rfl
    · rw [crosses_of_isLink hla, hAw, (Bool.and_eq_true_iff.mp hSa).1] at hc1; cases hc1
    · rw [crosses_of_isLink hlb, hAw, (Bool.and_eq_true_iff.mp hSb).1] at hc1; cases hc1
    · rw [crosses_of_isLink hlc, hAw, (Bool.and_eq_true_iff.mp hSc).1] at hc1; cases hc1
  | inr hIII =>
    have ⟨ea, eb, eB, xa, xb, _, _, _, _, _, _, _, hla, hlb, _, hSa, hSb, _, hinc, _⟩ := hIII
    have he1B : e1 = eB := by
      rcases (hinc e1).mp hi1 with rfl | rfl | rfl
      · rw [crosses_of_isLink hla, hAw, (Bool.and_eq_true_iff.mp hSa).1] at hc1; cases hc1
      · rw [crosses_of_isLink hlb, hAw, (Bool.and_eq_true_iff.mp hSb).1] at hc1; cases hc1
      · rfl
    have he2B : e2 = eB := by
      rcases (hinc e2).mp hi2 with rfl | rfl | rfl
      · rw [crosses_of_isLink hla, hAw, (Bool.and_eq_true_iff.mp hSa).1] at hc2; cases hc2
      · rw [crosses_of_isLink hlb, hAw, (Bool.and_eq_true_iff.mp hSb).1] at hc2; cases hc2
      · rfl
    exact he1B.trans he2B.symm

private theorem trimmedToSubgraph_edgeDisjoint {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (F1 F2 : Fin m → Bool)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3)
    (hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y)
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (hA_bdry : ∀ w : Fin n, A w = true → S w = false →
      G.crossEdges (fun x => x == w) (setCompl A) ≤ 1)
    (hF_disj : ∀ e : Fin m, F1 e = true → F2 e = false)
    (T1 T2 : List (Fin (m + n) × Fin (vertsOf (setInter A S)).length × Fin (vertsOf (setInter A S)).length))
    (hT1_cls : ∀ t ∈ T1, shoreCls G S A F1 F2 t.1 ≠ .only2)
    (hT2_cls : ∀ t ∈ T2, shoreCls G S A F1 F2 t.1 ≠ .only1)
    (hT_disj : ∀ t1 ∈ T1, ∀ t2 ∈ T2, t1.1 ≠ t2.1) :
    ∀ e : Fin m,
      (trimmedToSubgraph G S A hA_indep T1 F1).edges e = true →
      (trimmedToSubgraph G S A hA_indep T2 F2).edges e = false := by
  -- Helper: no Steiner vertex `w` is used by both `(T1, F1)` and `(T2, F2)`.
  have hst_disj : ∀ w : Fin n,
      usesSteiner G S A T1 F1 w = true → usesSteiner G S A T2 F2 w = false := by
    intro w h1
    cases h2 : usesSteiner G S A T2 F2 w
    · rfl
    · exfalso
      have ⟨hAw, hSw⟩ := usesSteiner_mem_AW h1
      unfold usesSteiner at h1 h2
      have h1' := (Bool.and_eq_true_iff.mp h1).2
      have h2' := (Bool.and_eq_true_iff.mp h2).2
      cases Bool.or_eq_true_iff.mp h1' with
      | inl hT1 =>
        have ⟨t1, ht1, hval1⟩ := List.any_eq_true.mp hT1
        have hv1 : t1.1.val = m + w.val := beq_iff_eq.mp hval1
        cases Bool.or_eq_true_iff.mp h2' with
        | inl hT2 =>
          have ⟨t2, ht2, hval2⟩ := List.any_eq_true.mp hT2
          have hv2 : t2.1.val = m + w.val := beq_iff_eq.mp hval2
          exact hT_disj t1 ht1 t2 ht2 (Fin.ext (hv1.trans hv2.symm))
        | inr hF2 =>
          have ⟨e2, _, he2⟩ := List.any_eq_true.mp hF2
          have ⟨h1e2, hF2e⟩ := Bool.and_eq_true_iff.mp he2
          have ⟨hc2, hi2⟩ := Bool.and_eq_true_iff.mp h1e2
          have hnoF1 : (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F1 e) = false := by
            cases hq : (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F1 e)
            · rfl
            · exfalso
              have ⟨e1, _, he1⟩ := List.any_eq_true.mp hq
              have ⟨h1e1, hF1e⟩ := Bool.and_eq_true_iff.mp he1
              have ⟨hc1, hi1⟩ := Bool.and_eq_true_iff.mp h1e1
              have heq := steiner_unique_cross_edge G S A hloopless hdeg3 hdist hA_indep hA_bdry
                hAw hSw hc1 hi1 hc2 hi2
              subst heq
              have := hF_disj e1 hF1e
              rw [this] at hF2e; cases hF2e
          have hcls2 : shoreCls G S A F1 F2 t1.1 = .only2 := by
            have hnotlt : ¬ (t1.1.val < m) := by omega
            have hweq : (⟨t1.1.val - m, by have := t1.1.isLt; omega⟩ : Fin n) = w := by
              apply Fin.ext; dsimp only; omega
            unfold shoreCls
            simp only [hnotlt, ↓reduceDIte, hweq, hAw, hSw, Bool.not_false, Bool.and_self,
              ↓reduceIte, hnoF1, Bool.false_eq_true, hF2]
          exact hT1_cls t1 ht1 hcls2
      | inr hF1 =>
        have ⟨e1, _, he1⟩ := List.any_eq_true.mp hF1
        have ⟨h1e1, hF1e⟩ := Bool.and_eq_true_iff.mp he1
        have ⟨hc1, hi1⟩ := Bool.and_eq_true_iff.mp h1e1
        cases Bool.or_eq_true_iff.mp h2' with
        | inl hT2 =>
          have ⟨t2, ht2, hval2⟩ := List.any_eq_true.mp hT2
          have hv2 : t2.1.val = m + w.val := beq_iff_eq.mp hval2
          have hcls1 : shoreCls G S A F1 F2 t2.1 = .only1 := by
            have hnotlt : ¬ (t2.1.val < m) := by omega
            have hweq : (⟨t2.1.val - m, by have := t2.1.isLt; omega⟩ : Fin n) = w := by
              apply Fin.ext; dsimp only; omega
            unfold shoreCls
            simp only [hnotlt, ↓reduceDIte, hweq, hAw, hSw, Bool.not_false, Bool.and_self, ↓reduceIte, hF1]
          exact hT2_cls t2 ht2 hcls1
        | inr hF2 =>
          have ⟨e2, _, he2⟩ := List.any_eq_true.mp hF2
          have ⟨h1e2, hF2e⟩ := Bool.and_eq_true_iff.mp he2
          have ⟨hc2, hi2⟩ := Bool.and_eq_true_iff.mp h1e2
          have heq := steiner_unique_cross_edge G S A hloopless hdeg3 hdist hA_indep hA_bdry
            hAw hSw hc1 hi1 hc2 hi2
          subst heq
          have := hF_disj e1 hF1e
          rw [this] at hF2e; cases hF2e
  intro e he1
  cases he2 : (trimmedToSubgraph G S A hA_indep T2 F2).edges e
  · rfl
  · exfalso
    unfold trimmedToSubgraph at he1 he2
    cases Bool.or_eq_true_iff.mp he1 with
    | inl h1I =>
      have ⟨hS1, hcls1⟩ := Bool.and_eq_true_iff.mp h1I
      have ⟨hSu, hSv⟩ := Bool.and_eq_true_iff.mp hS1
      cases Bool.or_eq_true_iff.mp he2 with
      | inl h2I =>
        have ⟨_, hcls2⟩ := Bool.and_eq_true_iff.mp h2I
        have ⟨t1, ht1, hv1⟩ := List.any_eq_true.mp hcls1
        have ⟨t2, ht2, hv2⟩ := List.any_eq_true.mp hcls2
        exact hT_disj t1 ht1 t2 ht2 (Fin.ext ((beq_iff_eq.mp hv1).trans (beq_iff_eq.mp hv2).symm))
      | inr h2W =>
        have ⟨_, hst2⟩ := Bool.and_eq_true_iff.mp h2W
        cases Bool.or_eq_true_iff.mp hst2 with
        | inl hu =>
          have h1 := (Bool.and_eq_true_iff.mp hSu).2
          have h2 := (usesSteiner_mem_AW hu).2
          rw [h1] at h2; cases h2
        | inr hv =>
          have h1 := (Bool.and_eq_true_iff.mp hSv).2
          have h2 := (usesSteiner_mem_AW hv).2
          rw [h1] at h2; cases h2
    | inr h1W =>
      have ⟨hAuv, hst1⟩ := Bool.and_eq_true_iff.mp h1W
      have ⟨hAu, hAv⟩ := Bool.and_eq_true_iff.mp hAuv
      cases Bool.or_eq_true_iff.mp he2 with
      | inl h2I =>
        have ⟨hS1, _⟩ := Bool.and_eq_true_iff.mp h2I
        have ⟨hSu, hSv⟩ := Bool.and_eq_true_iff.mp hS1
        cases Bool.or_eq_true_iff.mp hst1 with
        | inl hu =>
          have h1 := (Bool.and_eq_true_iff.mp hSu).2
          have h2 := (usesSteiner_mem_AW hu).2
          rw [h1] at h2; cases h2
        | inr hv =>
          have h1 := (Bool.and_eq_true_iff.mp hSv).2
          have h2 := (usesSteiner_mem_AW hv).2
          rw [h1] at h2; cases h2
      | inr h2W =>
        have ⟨_, hst2⟩ := Bool.and_eq_true_iff.mp h2W
        cases Bool.or_eq_true_iff.mp hst1 with
        | inl hu1 =>
          have hSu_f := (usesSteiner_mem_AW hu1).2
          cases Bool.or_eq_true_iff.mp hst2 with
          | inl hu2 =>
            have := hst_disj (G.u e) hu1
            rw [this] at hu2; cases hu2
          | inr hv2 =>
            have hSv_f := (usesSteiner_mem_AW hv2).2
            cases hA_indep e hAu hAv with
            | inl h => rw [hSu_f] at h; cases h
            | inr h => rw [hSv_f] at h; cases h
        | inr hv1 =>
          have hSv_f := (usesSteiner_mem_AW hv1).2
          cases Bool.or_eq_true_iff.mp hst2 with
          | inl hu2 =>
            have hSu_f := (usesSteiner_mem_AW hu2).2
            cases hA_indep e hAu hAv with
            | inl h => rw [hSu_f] at h; cases h
            | inr h => rw [hSv_f] at h; cases h
          | inr hv2 =>
            have := hst_disj (G.v e) hv1
            rw [this] at hv2; cases hv2

/-! ## 5. Case 1: Quasi-Bipartite Packing (Lemma 5) -/

/-- **Case 1 (Quasi-Bipartite Packing, Lemma 5 of `reference/A_independent.md`)**:
If `G` is loopless, `|S| ≥ 3`, `λ_G(S) ≥ 6`, every Steiner vertex has degree `3` with `3`
distinct neighbors, and `W = V \ S` is an independent set, then `G` admits `2` edge-disjoint
`S`-Steiner trees. -/
theorem case_quasi_bipartite_packing {n m : Nat}
    (G : Multigraph n m) (S : Fin n → Bool)
    (hS : 3 ≤ setCard S)
    (hconn : TermEdgeConnAtLeast G S 6)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3)
    (hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y)
    (hindep : ∀ e : Fin m, S (G.u e) = true ∨ S (G.v e) = true) :
    HasSteinerTreePacking G S 2 := by
  let A : Fin n → Bool := fun _ => true
  let F0 : Fin m → Bool := fun _ => false
  have hS1_eq : ∀ v, setInter A S v = S v := fun v => by simp [setInter, A]
  have hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true :=
    fun e _ _ => hindep e
  have hA_bdry : ∀ w : Fin n, A w = true → S w = false →
      G.crossEdges (fun x => x == w) (setCompl A) ≤ 1 := by
    intro w _ _
    have h0 : G.crossEdges (fun x => x == w) (setCompl A) = 0 := by
      unfold Multigraph.crossEdges Multigraph.crossesBetween setCompl
      exact countP_eq_zero_of_false _ (fun e => by simp [A]) (List.finRange m)
    omega
  have hk : 0 < (vertsOf (setInter A S)).length := by
    rw [inducedSubgraph_verts_eq, setCard_congr hS1_eq]
    omega
  have hcls_free : ∀ h : Fin (m + n), shoreCls G S A F0 F0 h = .free := by
    intro h
    unfold shoreCls
    by_cases hlt : h.val < m
    · simp [hlt]
    · simp only [hlt, ↓reduceDIte]
      have hfalse : ∀ w : Fin n,
          (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F0 e) = false := by
        intro w
        cases hq : (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F0 e)
        · rfl
        · have ⟨_, _, he⟩ := List.any_eq_true.mp hq
          simp [F0] at he
      split <;> simp [hfalse]
  have hcutA : G.cutSize A = 0 := cutSize_eq_zero_of_const G true
  -- Lower bound on total shoreWeight for any partition with ≥ 2 parts.
  have hweight_lb : ∀ p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length,
      2 ≤ numParts p →
      6 * numParts p ≤ listSum (List.finRange (m + n)) (shoreWeight G S A p) := by
    intro p hp2
    have hlb : 6 * numParts p ≤ listSum (List.finRange (vertsOf (setInter A S)).length)
        (fun c => G.cutSize (partSet G S A p c)) := by
      have h1 : 6 * numParts p = listSum (List.finRange (vertsOf (setInter A S)).length)
          (fun c => 6 * b2n (isUsed p c)) := by
        rw [listSum_mul_left, listSum_b2n]; rfl
      rw [h1]
      exact listSum_le _ (fun c _ => partSet_cutSize_ge_of_used G S A hconn p hp2 c)
    have hid := shore_cut_sum_identity G S A hloopless hdeg3 hdist hA_indep hA_bdry p
    rw [hcutA, Nat.zero_add] at hid
    omega
  -- Verify Lemma 4's cut condition for all pairs (p1, p2).
  have hcut_cond : ∀ p1 p2 : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length,
      numParts p1 + numParts p2 ≤
        phi (shoreInc G S A) (shoreCls G S A F0 F0) p1 p2 + 2 := by
    intro p1 p2
    have hp1_pos := numParts_pos hk p1
    have hp2_pos := numParts_pos hk p2
    have hw_le : ∀ p h, shoreWeight G S A p h ≤ 3 * b2n (crossesPart (shoreInc G S A) p h) :=
      fun p h => (shoreWeight_le_three_crosses G S A F0 F0 hloopless hdeg3 hdist hA_indep hA_bdry p h).1
    have hphi_eq : ∀ h, phiPred (shoreInc G S A) (shoreCls G S A F0 F0) p1 p2 h =
        (crossesPart (shoreInc G S A) p1 h || crossesPart (shoreInc G S A) p2 h) := by
      intro h; unfold phiPred; rw [hcls_free h]
    by_cases hp1 : 2 ≤ numParts p1
    · by_cases hp2 : 2 ≤ numParts p2
      · -- Both ≥ 2
        have h1 := hweight_lb p1 hp1
        have h2 := hweight_lb p2 hp2
        have hsum_le : listSum (List.finRange (m + n)) (shoreWeight G S A p1) +
            listSum (List.finRange (m + n)) (shoreWeight G S A p2) ≤
            6 * phi (shoreInc G S A) (shoreCls G S A F0 F0) p1 p2 := by
          rw [← listSum_add]
          have hrhs : 6 * phi (shoreInc G S A) (shoreCls G S A F0 F0) p1 p2 =
              listSum (List.finRange (m + n))
                (fun h => 6 * b2n (phiPred (shoreInc G S A) (shoreCls G S A F0 F0) p1 p2 h)) := by
            rw [listSum_mul_left, listSum_b2n]; rfl
          rw [hrhs]
          apply listSum_le
          intro h _
          have hw1 := hw_le p1 h
          have hw2 := hw_le p2 h
          rw [hphi_eq h]
          cases c1 : crossesPart (shoreInc G S A) p1 h <;>
            cases c2 : crossesPart (shoreInc G S A) p2 h <;>
            simp [b2n, c1, c2] at hw1 hw2 ⊢ <;> omega
        omega
      · -- numParts p1 ≥ 2, numParts p2 = 1
        have h1 := hweight_lb p1 hp1
        have hsum_le : listSum (List.finRange (m + n)) (shoreWeight G S A p1) ≤
            3 * phi (shoreInc G S A) (shoreCls G S A F0 F0) p1 p2 := by
          have hrhs : 3 * phi (shoreInc G S A) (shoreCls G S A F0 F0) p1 p2 =
              listSum (List.finRange (m + n))
                (fun h => 3 * b2n (phiPred (shoreInc G S A) (shoreCls G S A F0 F0) p1 p2 h)) := by
            rw [listSum_mul_left, listSum_b2n]; rfl
          rw [hrhs]
          apply listSum_le
          intro h _
          have hw1 := hw_le p1 h
          rw [hphi_eq h]
          cases c1 : crossesPart (shoreInc G S A) p1 h <;> simp [b2n, c1] at hw1 ⊢ <;> omega
        omega
    · by_cases hp2 : 2 ≤ numParts p2
      · -- numParts p1 = 1, numParts p2 ≥ 2
        have h2 := hweight_lb p2 hp2
        have hsum_le : listSum (List.finRange (m + n)) (shoreWeight G S A p2) ≤
            3 * phi (shoreInc G S A) (shoreCls G S A F0 F0) p1 p2 := by
          have hrhs : 3 * phi (shoreInc G S A) (shoreCls G S A F0 F0) p1 p2 =
              listSum (List.finRange (m + n))
                (fun h => 3 * b2n (phiPred (shoreInc G S A) (shoreCls G S A F0 F0) p1 p2 h)) := by
            rw [listSum_mul_left, listSum_b2n]; rfl
          rw [hrhs]
          apply listSum_le
          intro h _
          have hw2 := hw_le p2 h
          rw [hphi_eq h]
          cases c2 : crossesPart (shoreInc G S A) p2 h <;> simp [b2n, c2] at hw2 ⊢ <;> omega
        omega
      · -- Both = 1
        omega
  have ⟨T1, T2, hT1, hT2, _, _, hT_disj, _, _, hT1_conn, _, hT2_conn, _⟩ :=
    hypergraph_two_tree_packing hk (shoreInc G S A) (shoreCls G S A F0 F0) hcut_cond
  let J1 := trimmedToSubgraph G S A hA_indep T1 F0
  let J2 := trimmedToSubgraph G S A hA_indep T2 F0
  apply packing2_of_edgeDisjoint_connected J1 J2
  · exact trimmedToSubgraph_connected G S A hk hloopless hdeg3 hdist hA_indep hA_bdry T1 F0
      (fun t ht => (hT1 t ht).2) hT1_conn
  · exact trimmedToSubgraph_connected G S A hk hloopless hdeg3 hdist hA_indep hA_bdry T2 F0
      (fun t ht => (hT2 t ht).2) hT2_conn
  · intro s hs
    exact trimmedToSubgraph_spans_S1 hA_indep T1 F0 s (by rw [hS1_eq]; exact hs)
  · intro s hs
    exact trimmedToSubgraph_spans_S1 hA_indep T2 F0 s (by rw [hS1_eq]; exact hs)
  · exact trimmedToSubgraph_edgeDisjoint G S A F0 F0 hloopless hdeg3 hdist hA_indep hA_bdry
      (fun _ h => by cases h) T1 T2 (fun t ht => (hT1 t ht).1) (fun t ht => (hT2 t ht).1) hT_disj

/-! ## 6. Case 2: Minimal Nontrivial Shore Lifting (Lemma 7) -/

/-- Boundary edges `F_j = E(T_j^B) ∩ δ_G(A)` extracted from a tree `T_B` in `G / A`. -/
private def cutEdgesOfTree {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (T_B : Subgraph (contractShore G A)) (e : Fin m) : Bool :=
  (List.finRange (contractEdges G A).length).any (fun i =>
    (contractEdgeMap G A i == e) && T_B.edges i && G.crosses A e)

private theorem cutEdgesOfTree_iff {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (T_B : Subgraph (contractShore G A)) (e : Fin m) :
    cutEdgesOfTree G A T_B e = true ↔
      G.crosses A e = true ∧
      ∃ i : Fin (contractEdges G A).length, contractEdgeMap G A i = e ∧ T_B.edges i = true := by
  unfold cutEdgesOfTree
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro ⟨i, _, ⟨heq, hTe⟩, hcr⟩; exact ⟨hcr, i, heq, hTe⟩
  · intro ⟨hcr, i, heq, hTe⟩; exact ⟨i, mem_finRange i, ⟨heq, hTe⟩, hcr⟩

private theorem cutEdgesOfTree_disj {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    {TB0 TB1 : Subgraph (contractShore G A)}
    (hdisj : ∀ i : Fin (contractEdges G A).length, TB0.edges i = true → TB1.edges i = false)
    (e : Fin m) (h0 : cutEdgesOfTree G A TB0 e = true) :
    cutEdgesOfTree G A TB1 e = false := by
  cases h1 : cutEdgesOfTree G A TB1 e
  · rfl
  · exfalso
    have ⟨_, i0, hi0, he0⟩ := (cutEdgesOfTree_iff G A TB0 e).mp h0
    have ⟨_, i1, hi1, he1⟩ := (cutEdgesOfTree_iff G A TB1 e).mp h1
    have hieq : i0 = i1 := contractEdgeMap_inj G A (hi0.trans hi1.symm)
    subst hieq
    have := hdisj i0 he0
    rw [this] at he1; cases he1

private theorem cutEdgesOfTree_sum_le {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    {TB0 TB1 : Subgraph (contractShore G A)}
    (hdisj : ∀ i : Fin (contractEdges G A).length, TB0.edges i = true → TB1.edges i = false) :
    (List.finRange m).countP (cutEdgesOfTree G A TB0) +
    (List.finRange m).countP (cutEdgesOfTree G A TB1) ≤ G.cutSize A := by
  unfold Multigraph.cutSize
  rw [← listSum_b2n, ← listSum_b2n, ← listSum_b2n, ← listSum_add]
  apply listSum_le
  intro e _
  cases h0 : cutEdgesOfTree G A TB0 e
  · cases h1 : cutEdgesOfTree G A TB1 e
    · simp [b2n]
    · have hcr := ((cutEdgesOfTree_iff G A TB1 e).mp h1).1
      simp [b2n, hcr]
  · have h1 := cutEdgesOfTree_disj G A hdisj e h0
    have hcr := ((cutEdgesOfTree_iff G A TB0 e).mp h0).1
    simp [b2n, h1, hcr]

private theorem cutEdgesOfTree_pos {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hA_S : 2 ≤ setCard (setInter A S))
    (hB_S : 2 ≤ setCard (setInter (setCompl A) S))
    {T_B : Subgraph (contractShore G A)}
    (htree : IsSteinerTree (contractShore G A) (contractTerminals A S) T_B) :
    1 ≤ (List.finRange m).countP (cutEdgesOfTree G A T_B) := by
  have ⟨a, ha⟩ := (setCard_pos_iff (setInter A S)).mp (by omega)
  have ⟨hAa, hSa⟩ := Bool.and_eq_true_iff.mp ha
  have ⟨b, hb⟩ := (setCard_pos_iff (setInter (setCompl A) S)).mp (by omega)
  have ⟨hAb', hSb⟩ := Bool.and_eq_true_iff.mp hb
  have hAb : A b = false := by unfold setCompl at hAb'; cases h : A b <;> simp_all
  have hsA_term : contractTerminals A S (contractVertex A) = true :=
    (contractTerminals_iff A S (contractVertex A)).mpr ⟨a, contractProj_of_mem A hAa, hSa⟩
  have hb_term : contractTerminals A S (contractProj A b) = true :=
    (contractTerminals_iff A S (contractProj A b)).mpr ⟨b, rfl, hSb⟩
  have hsA_v : T_B.verts (contractVertex A) = true := htree.2.2 _ hsA_term
  have hb_v : T_B.verts (contractProj A b) = true := htree.2.2 _ hb_term
  have ⟨w⟩ := htree.1.2 (contractProj A b) (contractVertex A) hb_v hsA_v
  have hb_ne : (contractProj A b == contractVertex A) = false := by
    cases h : (contractProj A b == contractVertex A)
    · rfl
    · exact absurd (beq_iff_eq.mp h) (contractProj_ne_of_not_mem A hAb)
  have ⟨u', v', i, hi, hlink, _, _, hv', _, _, _, _⟩ :=
    w.firstHit (fun x => x == contractVertex A) hb_ne (beq_self_eq_true _)
  have hv_eq : v' = contractVertex A := beq_iff_eq.mp hv'
  subst hv_eq
  have hinc : isIncident (contractShore G A) (contractVertex A) i = true :=
    isIncident_of_isLink (isLink_symm hlink)
  have hcr : G.crosses A (contractEdgeMap G A i) = true :=
    (contractShore_incident_vertex_iff G A i).mp hinc
  have hmem : cutEdgesOfTree G A T_B (contractEdgeMap G A i) = true :=
    (cutEdgesOfTree_iff G A T_B _).mpr ⟨hcr, i, rfl, hi⟩
  have hpos := (countP_pos_iff (cutEdgesOfTree G A T_B) (List.finRange m)).mpr
    ⟨contractEdgeMap G A i, mem_finRange _, hmem⟩
  omega

private theorem edgeColor_beq_iff (a b : EdgeColor) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Double-counting bound: the number of `.only1` (resp. `.only2`) hyperedges is at most `|F1|` (resp. `|F2|`). -/
private theorem countP_shoreCls_le {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (F1 F2 : Fin m → Bool) :
    (List.finRange (m + n)).countP (fun h => shoreCls G S A F1 F2 h == .only1) ≤
      (List.finRange m).countP F1 ∧
    (List.finRange (m + n)).countP (fun h => shoreCls G S A F1 F2 h == .only2) ≤
      (List.finRange m).countP F2 := by
  have hbound : ∀ (F : Fin m → Bool) (P : Fin (m + n) → Bool),
      (∀ i : Fin m, P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩ = false) →
      (∀ w : Fin n, P ⟨m + w.val, Nat.add_lt_add_left w.isLt m⟩ = true →
        A w = true ∧ S w = false ∧
        ∃ e : Fin m, G.crosses A e = true ∧ isIncident G w e = true ∧ F e = true) →
      (List.finRange (m + n)).countP P ≤ (List.finRange m).countP F := by
    intro F P hP_left hP_right
    rw [← listSum_b2n, listSum_finRange_add]
    have hleft0 : listSum (List.finRange m)
        (fun i => b2n (P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩)) = 0 := by
      have hz : listSum (List.finRange m)
          (fun i => b2n (P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩)) =
          listSum (List.finRange m) (fun _ => 0) :=
        listSum_congr _ (fun i _ => by rw [hP_left i]; rfl)
      rw [hz, listSum_zero]
    rw [hleft0, Nat.zero_add]
    have hstep1 : listSum (List.finRange n)
        (fun w => b2n (P ⟨m + w.val, Nat.add_lt_add_left w.isLt m⟩)) ≤
        listSum (List.finRange n) (fun w =>
          listSum (List.finRange m) (fun e => b2n (A w && G.crosses A e && isIncident G w e && F e))) := by
      apply listSum_le
      intro w _
      cases hp : P ⟨m + w.val, Nat.add_lt_add_left w.isLt m⟩
      · simp [b2n]
      · have ⟨hAw, _, e, hcr, hi, hFe⟩ := hP_right w hp
        rw [listSum_b2n]
        have hpos := (countP_pos_iff (fun e => A w && G.crosses A e && isIncident G w e && F e)
          (List.finRange m)).mpr ⟨e, mem_finRange e, by simp [hAw, hcr, hi, hFe]⟩
        simp only [b2n, ↓reduceIte]
        omega
    rw [listSum_swap] at hstep1
    have hstep2 : listSum (List.finRange m) (fun e =>
        listSum (List.finRange n) (fun w => b2n (A w && G.crosses A e && isIncident G w e && F e))) ≤
        (List.finRange m).countP F := by
      rw [← listSum_b2n]
      apply listSum_le
      intro e _
      cases hFe : F e
      · have hz : listSum (List.finRange n)
            (fun w => b2n (A w && G.crosses A e && isIncident G w e && false)) =
            listSum (List.finRange n) (fun _ => 0) :=
          listSum_congr _ (fun w _ => by simp [b2n])
        rw [hz, listSum_zero]; simp [b2n]
      · cases hcr : G.crosses A e
        · have hz : listSum (List.finRange n)
              (fun w => b2n (A w && false && isIncident G w e && true)) =
              listSum (List.finRange n) (fun _ => 0) :=
            listSum_congr _ (fun w _ => by simp [b2n])
          rw [hz, listSum_zero]; simp [b2n]
        · unfold Multigraph.crosses at hcr
          cases hAu : A (G.u e) <;> cases hAv : A (G.v e)
          · simp [hAu, hAv] at hcr
          · have hle : listSum (List.finRange n)
                (fun w => b2n (A w && true && isIncident G w e && true)) ≤
                listSum (List.finRange n) (fun w => b2n (w == G.v e)) := by
              apply listSum_le
              intro w _
              cases hAw : A w
              · simp [b2n]
              · cases hi : isIncident G w e
                · simp [b2n]
                · unfold isIncident at hi
                  cases Bool.or_eq_true_iff.mp hi with
                  | inl hwu => rw [beq_iff_eq.mp hwu, hAw] at hAu; cases hAu
                  | inr hwv => simp [b2n, (beq_iff_eq.mp hwv).symm]
            have hrhs : listSum (List.finRange n) (fun w => b2n (w == G.v e)) = 1 := by
              rw [listSum_b2n, countP_finRange_beq]
            rw [hrhs] at hle
            exact hle
          · have hle : listSum (List.finRange n)
                (fun w => b2n (A w && true && isIncident G w e && true)) ≤
                listSum (List.finRange n) (fun w => b2n (w == G.u e)) := by
              apply listSum_le
              intro w _
              cases hAw : A w
              · simp [b2n]
              · cases hi : isIncident G w e
                · simp [b2n]
                · unfold isIncident at hi
                  cases Bool.or_eq_true_iff.mp hi with
                  | inl hwu => simp [b2n, (beq_iff_eq.mp hwu).symm]
                  | inr hwv => rw [beq_iff_eq.mp hwv, hAw] at hAv; cases hAv
            have hrhs : listSum (List.finRange n) (fun w => b2n (w == G.u e)) = 1 := by
              rw [listSum_b2n, countP_finRange_beq]
            rw [hrhs] at hle
            exact hle
          · simp [hAu, hAv] at hcr
    exact Nat.le_trans hstep1 hstep2
  constructor
  · apply hbound F1 (fun h => shoreCls G S A F1 F2 h == .only1)
    · intro i; unfold shoreCls; simp [i.isLt]; rfl
    · intro w hh
      have hcls : shoreCls G S A F1 F2 ⟨m + w.val, Nat.add_lt_add_left w.isLt m⟩ = .only1 :=
        (edgeColor_beq_iff _ _).mp hh
      have hnotlt : ¬ (m + w.val < m) := by omega
      have hweq : (⟨(m + w.val) - m, by have := w.isLt; omega⟩ : Fin n) = w := by
        apply Fin.ext; dsimp only; omega
      unfold shoreCls at hcls
      simp only [hnotlt, ↓reduceDIte, hweq] at hcls
      cases hAW : (A w && !S w)
      · rw [hAW] at hcls; simp at hcls
      · have ⟨hAw, hSw'⟩ := Bool.and_eq_true_iff.mp hAW
        have hSw : S w = false := by cases h : S w <;> simp_all
        simp only [hAW, ↓reduceIte] at hcls
        cases hq1 : (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F1 e)
        · simp only [hq1, Bool.false_eq_true, ↓reduceIte] at hcls
          cases hq2 : (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F2 e) <;>
            simp [hq2] at hcls
        · have ⟨e, _, he⟩ := List.any_eq_true.mp hq1
          have ⟨h1, hFe⟩ := Bool.and_eq_true_iff.mp he
          have ⟨hcr, hi⟩ := Bool.and_eq_true_iff.mp h1
          exact ⟨hAw, hSw, e, hcr, hi, hFe⟩
  · apply hbound F2 (fun h => shoreCls G S A F1 F2 h == .only2)
    · intro i; unfold shoreCls; simp [i.isLt]; rfl
    · intro w hh
      have hcls : shoreCls G S A F1 F2 ⟨m + w.val, Nat.add_lt_add_left w.isLt m⟩ = .only2 :=
        (edgeColor_beq_iff _ _).mp hh
      have hnotlt : ¬ (m + w.val < m) := by omega
      have hweq : (⟨(m + w.val) - m, by have := w.isLt; omega⟩ : Fin n) = w := by
        apply Fin.ext; dsimp only; omega
      unfold shoreCls at hcls
      simp only [hnotlt, ↓reduceDIte, hweq] at hcls
      cases hAW : (A w && !S w)
      · rw [hAW] at hcls; simp at hcls
      · have ⟨hAw, hSw'⟩ := Bool.and_eq_true_iff.mp hAW
        have hSw : S w = false := by cases h : S w <;> simp_all
        simp only [hAW, ↓reduceIte] at hcls
        cases hq1 : (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F1 e)
        · simp only [hq1, Bool.false_eq_true, ↓reduceIte] at hcls
          cases hq2 : (List.finRange m).any (fun e => G.crosses A e && isIncident G w e && F2 e)
          · simp [hq2] at hcls
          · have ⟨e, _, he⟩ := List.any_eq_true.mp hq2
            have ⟨h1, hFe⟩ := Bool.and_eq_true_iff.mp he
            have ⟨hcr, hi⟩ := Bool.and_eq_true_iff.mp h1
            exact ⟨hAw, hSw, e, hcr, hi, hFe⟩
        · simp only [hq1, ↓reduceIte] at hcls; cases hcls

/-- Splice a tree `T_B` in `G / A` with an internal subgraph `J ⊆ G[A]` spanning `V_A(F)`. -/
private def spliceSubgraph {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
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

private theorem lt_outside_of_ne_contractVertex {n : Nat} {A : Fin n → Bool}
    {z' : Fin ((outsideVerts A).length + 1)} (hz : z' ≠ contractVertex A) :
    z'.val < (outsideVerts A).length := by
  have hlt := z'.isLt
  by_cases h : z'.val < (outsideVerts A).length
  · exact h
  · exfalso
    apply hz
    apply Fin.ext
    simp only [contractVertex]
    omega

/-- Inverse of `contractProj A` on `V(G / A) \ {contractVertex A}`. -/
private def unproj {n : Nat} (A : Fin n → Bool)
    (z' : Fin ((outsideVerts A).length + 1)) (hz : z' ≠ contractVertex A) : Fin n :=
  (outsideVerts A)[z'.val]'(lt_outside_of_ne_contractVertex hz)

private theorem unproj_not_A {n : Nat} (A : Fin n → Bool)
    (z' : Fin ((outsideVerts A).length + 1)) (hz : z' ≠ contractVertex A) :
    A (unproj A z' hz) = false :=
  (mem_outsideVerts_iff A _).mp
    (getElem_mem_list (outsideVerts A) z'.val (lt_outside_of_ne_contractVertex hz))

private theorem contractProj_unproj {n : Nat} (A : Fin n → Bool)
    (z' : Fin ((outsideVerts A).length + 1)) (hz : z' ≠ contractVertex A) :
    contractProj A (unproj A z' hz) = z' := by
  unfold unproj
  have hlt := lt_outside_of_ne_contractVertex hz
  have h := contractProj_outside_getElem A ⟨z'.val, hlt⟩
  exact h.trans (Fin.ext rfl)

private theorem unproj_contractProj {n : Nat} (A : Fin n → Bool) {x : Fin n} (hAx : A x = false) :
    unproj A (contractProj A x) (contractProj_ne_of_not_mem A hAx) = x :=
  contractProj_inj_outside A (unproj_not_A A _ _) hAx (contractProj_unproj A _ _)

/-- Lift a walk in `T_B` that avoids `contractVertex A` to a walk in `spliceSubgraph`. -/
private def liftOutsideWalk {n m : Nat} {G : Multigraph n m} {A : Fin n → Bool}
    {T_B : Subgraph (contractShore G A)} {J : Subgraph G}
    (hJ_in_A : ∀ e : Fin m, J.edges e = true → A (G.u e) = true ∧ A (G.v e) = true)
    (hJ_VA : ∀ e : Fin m, cutEdgesOfTree G A T_B e = true →
      ∀ v : Fin n, A v = true → isIncident G v e = true → J.verts v = true)
    {a' b' : Fin ((outsideVerts A).length + 1)} :
    (w : Walk T_B a' b') →
    (ha : a' ≠ contractVertex A) →
    (hb : b' ≠ contractVertex A) →
    (havoid : ∀ z', z' ∈ w.vertList → z' ≠ contractVertex A) →
    Walk (spliceSubgraph G A T_B J hJ_in_A hJ_VA) (unproj A a' ha) (unproj A b' hb)
  | .nil hx, ha, hb, _ => by
    have hEq : unproj A a' ha = unproj A a' hb := rfl
    refine hEq ▸ Walk.nil ?_
    unfold spliceSubgraph
    dsimp only
    rw [unproj_not_A A a' ha]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [contractProj_unproj A a' ha]
    exact hx
  | @Walk.cons _ _ _ _ a' y' _ i hi hlink rest, ha, hb, havoid => by
    have hy : y' ≠ contractVertex A := havoid y' (List.Mem.tail _ rest.start_mem_vertList)
    have havoid' : ∀ z', z' ∈ rest.vertList → z' ≠ contractVertex A :=
      fun z' hz' => havoid z' (List.Mem.tail _ hz')
    let e := contractEdgeMap G A i
    have he_H : (spliceSubgraph G A T_B J hJ_in_A hJ_VA).edges e = true := by
      unfold spliceSubgraph
      apply Bool.or_eq_true_iff.mpr; right
      exact List.any_eq_true.mpr ⟨i, mem_finRange i, by simp [e, hi]⟩
    have hlink_G : G.isLink e (unproj A a' ha) (unproj A y' hy) := by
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
        have h1 : G.u e = unproj A a' ha :=
          contractProj_inj_outside A hAu (unproj_not_A A a' ha) (h.1.trans (contractProj_unproj A a' ha).symm)
        have h2 : G.v e = unproj A y' hy :=
          contractProj_inj_outside A hAv (unproj_not_A A y' hy) (h.2.trans (contractProj_unproj A y' hy).symm)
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
        have h1 : G.u e = unproj A y' hy :=
          contractProj_inj_outside A hAu (unproj_not_A A y' hy) (h.1.trans (contractProj_unproj A y' hy).symm)
        have h2 : G.v e = unproj A a' ha :=
          contractProj_inj_outside A hAv (unproj_not_A A a' ha) (h.2.trans (contractProj_unproj A a' ha).symm)
        exact Or.inr ⟨h1, h2⟩
    exact Walk.cons e he_H hlink_G (liftOutsideWalk hJ_in_A hJ_VA rest hy hb havoid')

private theorem spliceSubgraph_connected {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (T_B : Subgraph (contractShore G A)) (J : Subgraph G)
    (hJ_verts_A : ∀ v : Fin n, J.verts v = true → A v = true)
    (hJ_in_A : ∀ e : Fin m, J.edges e = true → A (G.u e) = true ∧ A (G.v e) = true)
    (hJ_VA : ∀ e : Fin m, cutEdgesOfTree G A T_B e = true →
      ∀ v : Fin n, A v = true → isIncident G v e = true → J.verts v = true)
    (hJ_conn : J.IsConnected)
    (hTB_conn : T_B.IsConnected)
    (hsA_mem : T_B.verts (contractVertex A) = true) :
    (spliceSubgraph G A T_B J hJ_in_A hJ_VA).IsConnected := by
  let H := spliceSubgraph G A T_B J hJ_in_A hJ_VA
  have hJ_le_V : ∀ v, J.verts v = true → H.verts v = true := fun v hv => by
    unfold H spliceSubgraph
    simp [hJ_verts_A v hv, hv]
  have hJ_le_E : ∀ e, J.edges e = true → H.edges e = true := fun e he => by
    unfold H spliceSubgraph; simp [he]
  have ⟨v0, hv0⟩ := hJ_conn.1
  -- Every vertex `x` of `H` connects in `H` to `v0`.
  have hto_v0 : ∀ x : Fin n, H.verts x = true → Nonempty (Walk H x v0) := by
    intro x hx
    cases hAx : A x
    · -- x ∉ A: walk in T_B from contractProj A x to contractVertex A, stop at firstHit
      have hx_TB : T_B.verts (contractProj A x) = true := by
        unfold H spliceSubgraph at hx
        simpa [hAx] using hx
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
      have wpref : Walk H x (unproj A u' hu'_ne) :=
        (unproj_contractProj A hAx) ▸ liftOutsideWalk hJ_in_A hJ_VA pref hx'_ne hu'_ne havoid
      let e := contractEdgeMap G A i
      have he_H : H.edges e = true := by
        unfold H spliceSubgraph
        apply Bool.or_eq_true_iff.mpr; right
        exact List.any_eq_true.mpr ⟨i, mem_finRange i, by simp [e, hi]⟩
      have hinc_sA : isIncident (contractShore G A) (contractVertex A) i = true :=
        isIncident_of_isLink (isLink_symm hlink)
      have hcr : G.crosses A e = true := (contractShore_incident_vertex_iff G A i).mp hinc_sA
      have hFe : cutEdgesOfTree G A T_B e = true :=
        (cutEdgesOfTree_iff G A T_B e).mpr ⟨hcr, i, rfl, hi⟩
      -- Identify the A-endpoint `a_e` and outside-endpoint `unproj A u'` of `e`.
      have ⟨a_e, hAa, hlink_e⟩ : ∃ a_e : Fin n, A a_e = true ∧ G.isLink e (unproj A u' hu'_ne) a_e := by
        have hl' : (contractProj A (G.u e) = u' ∧ contractProj A (G.v e) = contractVertex A) ∨
                   (contractProj A (G.u e) = contractVertex A ∧ contractProj A (G.v e) = u') := hlink
        cases hl' with
        | inl h =>
          have hAu : A (G.u e) = false := by
            cases hu : A (G.u e)
            · rfl
            · exact absurd ((contractProj_of_mem A hu).symm.trans h.1).symm hu'_ne
          have hAv : A (G.v e) = true := (contractProj_eq_vertex_iff A (G.v e)).mp h.2
          have hu_eq : G.u e = unproj A u' hu'_ne :=
            contractProj_inj_outside A hAu (unproj_not_A A u' hu'_ne)
              (h.1.trans (contractProj_unproj A u' hu'_ne).symm)
          exact ⟨G.v e, hAv, Or.inl ⟨hu_eq, rfl⟩⟩
        | inr h =>
          have hAv : A (G.v e) = false := by
            cases hv : A (G.v e)
            · rfl
            · exact absurd ((contractProj_of_mem A hv).symm.trans h.2).symm hu'_ne
          have hAu : A (G.u e) = true := (contractProj_eq_vertex_iff A (G.u e)).mp h.1
          have hv_eq : G.v e = unproj A u' hu'_ne :=
            contractProj_inj_outside A hAv (unproj_not_A A u' hu'_ne)
              (h.2.trans (contractProj_unproj A u' hu'_ne).symm)
          exact ⟨G.u e, hAu, Or.inr ⟨rfl, hv_eq⟩⟩
      have ha_J : J.verts a_e = true := hJ_VA e hFe a_e hAa (isIncident_of_isLink (isLink_symm hlink_e))
      have ⟨wJ⟩ := hJ_conn.2 a_e v0 ha_J hv0
      exact ⟨wpref.append (Walk.cons e he_H hlink_e (wJ.of_le hJ_le_V hJ_le_E))⟩
    · -- x ∈ A: walk inside J, lifted to H
      have hx_J : J.verts x = true := by
        unfold H spliceSubgraph at hx
        simpa [hAx] using hx
      have ⟨wJ⟩ := hJ_conn.2 x v0 hx_J hv0
      exact ⟨wJ.of_le hJ_le_V hJ_le_E⟩
  refine ⟨⟨v0, hJ_le_V v0 hv0⟩, ?_⟩
  intro x y hx hy
  have ⟨wx⟩ := hto_v0 x hx
  have ⟨wy⟩ := hto_v0 y hy
  exact ⟨wx.append wy.reverse⟩

private theorem spliceSubgraph_edgeDisjoint {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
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
      (spliceSubgraph G A TB0 J1 hJ1_in_A hJ1_VA).edges e = true →
      (spliceSubgraph G A TB1 J2 hJ2_in_A hJ2_VA).edges e = false := by
  intro e he1
  cases he2 : (spliceSubgraph G A TB1 J2 hJ2_in_A hJ2_VA).edges e
  · rfl
  · exfalso
    unfold spliceSubgraph at he1 he2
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
        subst hieq
        have := hTB_disj i1 hTi1
        rw [this] at hTi2; cases hTi2

/-- **Case 2 (Minimal Nontrivial Shore Lifting, Lemma 7 of `reference/A_independent.md`)**:
Given an inclusion-minimal nontrivial tight `6`-cut shore `A` (with `A ∩ W` independent and
every `w ∈ A ∩ W` sending at most `1` edge to `Aᶜ`), any `2`-Steiner tree packing of the
contracted graph `(G / A, contractTerminals A S)` lifts back to a `2`-Steiner tree packing
of `(G, S)`. -/
theorem case_minimal_shore_lifting {n m : Nat}
    (G : Multigraph n m) (S A : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S 6)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3)
    (hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y)
    (hA_S : 2 ≤ setCard (setInter A S))
    (hB_S : 2 ≤ setCard (setInter (setCompl A) S))
    (hA_cut : G.cutSize A = 6)
    (hA_min : ∀ X : Fin n → Bool,
      2 ≤ setCard (setInter X S) → 2 ≤ setCard (setInter (setCompl X) S) →
      G.cutSize X = 6 → setCard A ≤ setCard X)
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (hA_bdry : ∀ w : Fin n, A w = true → S w = false →
      G.crossEdges (fun x => x == w) (setCompl A) ≤ 1)
    (hpack_B : HasSteinerTreePacking (contractShore G A) (contractTerminals A S) 2) :
    HasSteinerTreePacking G S 2 := by
  have ⟨TB, hTB_tree, hTB_disj_all⟩ := hpack_B
  let TB0 := TB ⟨0, by omega⟩
  let TB1 := TB ⟨1, by omega⟩
  have hTB0_tree : IsSteinerTree (contractShore G A) (contractTerminals A S) TB0 :=
    hTB_tree ⟨0, by omega⟩
  have hTB1_tree : IsSteinerTree (contractShore G A) (contractTerminals A S) TB1 :=
    hTB_tree ⟨1, by omega⟩
  have hTB_disj : ∀ i : Fin (contractEdges G A).length, TB0.edges i = true → TB1.edges i = false :=
    hTB_disj_all ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this)
  let F1 := cutEdgesOfTree G A TB0
  let F2 := cutEdgesOfTree G A TB1
  have hF_disj : ∀ e : Fin m, F1 e = true → F2 e = false :=
    cutEdgesOfTree_disj G A hTB_disj
  have hF1_pos : 1 ≤ (List.finRange m).countP F1 :=
    cutEdgesOfTree_pos G S A hA_S hB_S hTB0_tree
  have hF2_pos : 1 ≤ (List.finRange m).countP F2 :=
    cutEdgesOfTree_pos G S A hA_S hB_S hTB1_tree
  have hF_sum : (List.finRange m).countP F1 + (List.finRange m).countP F2 ≤ 6 := by
    have hle : (List.finRange m).countP F1 + (List.finRange m).countP F2 ≤ G.cutSize A :=
      cutEdgesOfTree_sum_le G A hTB_disj
    omega
  have ⟨hcls1_le, hcls2_le⟩ := countP_shoreCls_le G S A F1 F2
  have hk : 0 < (vertsOf (setInter A S)).length := by
    rw [inducedSubgraph_verts_eq]; omega
  -- Verify Lemma 4's cut condition (Step 4 of Lemma 7).
  have hcut_cond : ∀ p1 p2 : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length,
      numParts p1 + numParts p2 ≤
        phi (shoreInc G S A) (shoreCls G S A F1 F2) p1 p2 + 2 := by
    intro p1 p2
    have hp1_pos := numParts_pos hk p1
    have hp2_pos := numParts_pos hk p2
    have hw_spec := shoreWeight_le_three_crosses G S A F1 F2 hloopless hdeg3 hdist hA_indep hA_bdry
    have hsum_lb : ∀ p : Fin (vertsOf (setInter A S)).length → Fin (vertsOf (setInter A S)).length,
        2 ≤ numParts p →
        6 * numParts p ≤ listSum (List.finRange (vertsOf (setInter A S)).length)
          (fun c => G.cutSize (partSet G S A p c)) := by
      intro p hp2
      have h1 : 6 * numParts p = listSum (List.finRange (vertsOf (setInter A S)).length)
          (fun c => 6 * b2n (isUsed p c)) := by
        rw [listSum_mul_left, listSum_b2n]; rfl
      rw [h1]
      exact listSum_le _ (fun c _ => partSet_cutSize_ge_of_used G S A hconn p hp2 c)
    by_cases hp1 : 2 ≤ numParts p1
    · by_cases hp2 : 2 ≤ numParts p2
      · -- Case C: both numParts p1 ≥ 2 and numParts p2 ≥ 2
        let rho1 : Fin (m + n) → Bool := fun h =>
          (shoreCls G S A F1 F2 h == .only1) &&
          !crossesPart (shoreInc G S A) p1 h &&
          crossesPart (shoreInc G S A) p2 h
        let rho2 : Fin (m + n) → Bool := fun h =>
          (shoreCls G S A F1 F2 h == .only2) &&
          !crossesPart (shoreInc G S A) p2 h &&
          crossesPart (shoreInc G S A) p1 h
        have hr1_le : (List.finRange (m + n)).countP rho1 ≤ (List.finRange m).countP F1 :=
          Nat.le_trans (countP_le_of_imp rho1 (fun h => shoreCls G S A F1 F2 h == .only1)
            (fun h hh => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1) _) hcls1_le
        have hr2_le : (List.finRange (m + n)).countP rho2 ≤ (List.finRange m).countP F2 :=
          Nat.le_trans (countP_le_of_imp rho2 (fun h => shoreCls G S A F1 F2 h == .only2)
            (fun h hh => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1) _) hcls2_le
        have hw_pair_le : listSum (List.finRange (m + n)) (shoreWeight G S A p1) +
            listSum (List.finRange (m + n)) (shoreWeight G S A p2) ≤
            6 * phi (shoreInc G S A) (shoreCls G S A F1 F2) p1 p2 +
            (List.finRange (m + n)).countP rho1 +
            (List.finRange (m + n)).countP rho2 := by
          rw [← listSum_add]
          have hrhs : 6 * phi (shoreInc G S A) (shoreCls G S A F1 F2) p1 p2 +
              (List.finRange (m + n)).countP rho1 +
              (List.finRange (m + n)).countP rho2 =
              listSum (List.finRange (m + n)) (fun h =>
                (6 * b2n (phiPred (shoreInc G S A) (shoreCls G S A F1 F2) p1 p2 h) +
                 b2n (rho1 h)) + b2n (rho2 h)) := by
            rw [listSum_add, listSum_add, listSum_mul_left, listSum_b2n, listSum_b2n, listSum_b2n]
            rfl
          rw [hrhs]
          apply listSum_le
          intro h _
          have ⟨hw1_le, hw1_eq⟩ := hw_spec p1 h
          have ⟨hw2_le, hw2_eq⟩ := hw_spec p2 h
          unfold phiPred
          dsimp only [rho1, rho2]
          cases hcls : shoreCls G S A F1 F2 h
          · cases c1 : crossesPart (shoreInc G S A) p1 h <;>
              cases c2 : crossesPart (shoreInc G S A) p2 h <;>
              simp [b2n, c1, c2] at hw1_le hw2_le ⊢ <;> omega
          · have heq1 := hw1_eq (by simp [hcls])
            have heq2 := hw2_eq (by simp [hcls])
            rw [heq1, heq2]
            have hb11 : (EdgeColor.only1 == EdgeColor.only1) = true := rfl
            have hb12 : (EdgeColor.only1 == EdgeColor.only2) = false := rfl
            cases c1 : crossesPart (shoreInc G S A) p1 h <;>
              cases c2 : crossesPart (shoreInc G S A) p2 h <;>
              simp [b2n, hb11, hb12]
          · have heq1 := hw1_eq (by simp [hcls])
            have heq2 := hw2_eq (by simp [hcls])
            rw [heq1, heq2]
            have hb22 : (EdgeColor.only2 == EdgeColor.only2) = true := rfl
            have hb21 : (EdgeColor.only2 == EdgeColor.only1) = false := rfl
            cases c1 : crossesPart (shoreInc G S A) p1 h <;>
              cases c2 : crossesPart (shoreInc G S A) p2 h <;>
              simp [b2n, hb22, hb21]
        have hsum1_lb := hsum_lb p1 hp1
        have hsum2_lb := hsum_lb p2 hp2
        have hid1 := shore_cut_sum_identity G S A hloopless hdeg3 hdist hA_indep hA_bdry p1
        have hid2 := shore_cut_sum_identity G S A hloopless hdeg3 hdist hA_indep hA_bdry p2
        rw [hA_cut] at hid1 hid2
        apply Classical.byContradiction
        intro hnot
        -- Equality must hold throughout: sum1 = 6 * numParts p1 AND countP rho1 ≥ 1!
        have hsum1_eq : listSum (List.finRange (vertsOf (setInter A S)).length)
            (fun c => 6 * b2n (isUsed p1 c)) =
            listSum (List.finRange (vertsOf (setInter A S)).length)
            (fun c => G.cutSize (partSet G S A p1 c)) := by
          have hlhs : listSum (List.finRange (vertsOf (setInter A S)).length)
              (fun c => 6 * b2n (isUsed p1 c)) = 6 * numParts p1 := by
            rw [listSum_mul_left, listSum_b2n]; rfl
          omega
        have hr1_pos : 0 < (List.finRange (m + n)).countP rho1 := by omega
        have ⟨h, _, hrho1⟩ := (countP_pos_iff rho1 (List.finRange (m + n))).mp hr1_pos
        have ⟨hrho1a, _⟩ := Bool.and_eq_true_iff.mp hrho1
        have ⟨hcls_b, hncr1_b⟩ := Bool.and_eq_true_iff.mp hrho1a
        have hcls_h : shoreCls G S A F1 F2 h = .only1 := (edgeColor_beq_iff _ _).mp hcls_b
        have hncr1 : crossesPart (shoreInc G S A) p1 h = false := by
          cases hc : crossesPart (shoreInc G S A) p1 h <;> simp_all
        -- Extract the Class III Steiner vertex `w` corresponding to `h` and its two distinct neighbors in `S1`.
        have hnotlt : ¬ (h.val < m) := by
          intro hlt; unfold shoreCls at hcls_h; simp [hlt] at hcls_h
        let w : Fin n := ⟨h.val - m, by have := h.isLt; omega⟩
        have hAW_w : A w = true ∧ S w = false := by
          unfold shoreCls at hcls_h
          simp only [hnotlt, ↓reduceDIte] at hcls_h
          cases hAW : (A w && !S w)
          · simp [w, hAW] at hcls_h
          · have ⟨hAw, hSw'⟩ := Bool.and_eq_true_iff.mp hAW
            exact ⟨hAw, by cases hh : S w <;> simp_all⟩
        have ⟨i1, i2, hi12, hinc1, hinc2⟩ :
            ∃ i1 i2 : Fin (vertsOf (setInter A S)).length,
              i1 ≠ i2 ∧ shoreInc G S A h i1 = true ∧ shoreInc G S A h i2 = true := by
          have hinc_w : ∀ i, shoreInc G S A h i = adjLink G w (toVert S A i) := by
            intro i; unfold shoreInc
            simp only [hnotlt, ↓reduceDIte]
            change (if A w && !S w then adjLink G w (toVert S A i) else false) = adjLink G w (toVert S A i)
            simp [hAW_w.1, hAW_w.2]
          cases steiner_classify G S A hloopless hdeg3 hdist hA_indep hA_bdry w hAW_w.1 hAW_w.2 with
          | inl hII =>
            have ⟨_, _, _, x1, x2, _, _, _, _, hx12, _, _, _, _, _, hS1, hS2, _, _, hadj⟩ := hII
            let i1 := toIdx S A x1 hS1
            let i2 := toIdx S A x2 hS2
            have hi12 : i1 ≠ i2 := fun heq => hx12 (by simpa [i1, i2, toVert_toIdx] using congrArg (toVert S A) heq)
            exact ⟨i1, i2, hi12,
              by rw [hinc_w, hadj]; left; exact toVert_toIdx S A x1 hS1,
              by rw [hinc_w, hadj]; right; left; exact toVert_toIdx S A x2 hS2⟩
          | inr hIII =>
            have ⟨_, _, _, x1, x2, _, _, _, _, hx12, _, _, _, _, _, hS1, hS2, _, _, hadj⟩ := hIII
            let i1 := toIdx S A x1 hS1
            let i2 := toIdx S A x2 hS2
            have hi12 : i1 ≠ i2 := fun heq => hx12 (by simpa [i1, i2, toVert_toIdx] using congrArg (toVert S A) heq)
            exact ⟨i1, i2, hi12,
              by rw [hinc_w, hadj]; left; exact toVert_toIdx S A x1 hS1,
              by rw [hinc_w, hadj]; right; left; exact toVert_toIdx S A x2 hS2⟩
        have hp1_eq : p1 i1 = p1 i2 := by
          apply Classical.byContradiction
          intro hne
          have hcr := (crossesPart_iff (shoreInc G S A) p1 h).mpr ⟨i1, i2, hinc1, hinc2, hne⟩
          rw [hcr] at hncr1; cases hncr1
        -- Examine the tight 6-cut shore `X := partSet G S A p1 (p1 i1) ⊊ A`.
        let c := p1 i1
        let X := partSet G S A p1 c
        have hX_cut : G.cutSize X = 6 := by
          have hall := listSum_eq_of_le_and_sum_eq (List.finRange (vertsOf (setInter A S)).length)
            (fun c' _ => partSet_cutSize_ge_of_used G S A hconn p1 hp1 c') hsum1_eq c (mem_finRange c)
          have hused : isUsed p1 c = true := isUsed_self p1 i1
          rw [hused] at hall
          simp only [b2n, ↓reduceIte, Nat.mul_one] at hall
          exact hall.symm
        have hX_S : 2 ≤ setCard (setInter X S) := by
          rw [setCard_ge_two_iff]
          refine ⟨toVert S A i1, toVert S A i2, fun heq => hi12 (toVert_inj S A heq), ?_, ?_⟩
          · have hS1 := (Bool.and_eq_true_iff.mp (toVert_mem_S1 S A i1)).2
            have hX1 : X (toVert S A i1) = true := by
              dsimp [X, c]; rw [partSet_of_toVert, beq_self_eq_true]
            simp [setInter, hX1, hS1]
          · have hS2 := (Bool.and_eq_true_iff.mp (toVert_mem_S1 S A i2)).2
            have hX2 : X (toVert S A i2) = true := by
              dsimp [X, c]; rw [partSet_of_toVert, hp1_eq, beq_self_eq_true]
            simp [setInter, hX2, hS2]
        have hXc_S : 2 ≤ setCard (setInter (setCompl X) S) := by
          have hle : setCard (setInter (setCompl A) S) ≤ setCard (setInter (setCompl X) S) := by
            apply setCard_le
            intro v hv
            have ⟨hAv', hSv⟩ := Bool.and_eq_true_iff.mp hv
            have hAv : A v = false := by unfold setCompl at hAv'; cases hh : A v <;> simp_all
            have hXv : X v = false := partSet_of_not_A G S A p1 c v hAv
            simp [setInter, setCompl, hXv, hSv]
          omega
        have hX_lt : setCard X < setCard A := by
          have ⟨ia, ib, hne⟩ := (numParts_ge_two_iff p1).mp hp1
          have ⟨j, hj⟩ : ∃ j, p1 j ≠ c := by
            by_cases hpc : p1 ia = c
            · exact ⟨ib, fun hb => hne (hpc.trans hb.symm)⟩
            · exact ⟨ia, hpc⟩
          apply setCard_lt (fun v hv => partSet_subset_A G S A p1 c v hv)
          refine ⟨toVert S A j, (Bool.and_eq_true_iff.mp (toVert_mem_S1 S A j)).1, ?_⟩
          rw [partSet_of_toVert]
          cases hjb : (p1 j == c)
          · rfl
          · exact absurd (beq_iff_eq.mp hjb) hj
        have hmin := hA_min X hX_S hXc_S hX_cut
        omega
      · -- Case B1: numParts p1 ≥ 2, numParts p2 = 1
        have hsum1_lb := hsum_lb p1 hp1
        have hid1 := shore_cut_sum_identity G S A hloopless hdeg3 hdist hA_indep hA_bdry p1
        rw [hA_cut] at hid1
        have hw_le1 : listSum (List.finRange (m + n)) (shoreWeight G S A p1) ≤
            3 * phi (shoreInc G S A) (shoreCls G S A F1 F2) p1 p2 +
            (List.finRange (m + n)).countP (fun h => shoreCls G S A F1 F2 h == .only2) := by
          have hrhs : 3 * phi (shoreInc G S A) (shoreCls G S A F1 F2) p1 p2 +
              (List.finRange (m + n)).countP (fun h => shoreCls G S A F1 F2 h == .only2) =
              listSum (List.finRange (m + n)) (fun h =>
                3 * b2n (phiPred (shoreInc G S A) (shoreCls G S A F1 F2) p1 p2 h) +
                b2n (shoreCls G S A F1 F2 h == .only2)) := by
            rw [listSum_add, listSum_mul_left, listSum_b2n, listSum_b2n]; rfl
          rw [hrhs]
          apply listSum_le
          intro h _
          have ⟨hw1_le, hw1_eq⟩ := hw_spec p1 h
          unfold phiPred
          cases hcls : shoreCls G S A F1 F2 h
          · cases c1 : crossesPart (shoreInc G S A) p1 h <;>
              simp [b2n, c1] at hw1_le ⊢ <;> omega
          · cases c1 : crossesPart (shoreInc G S A) p1 h <;>
              simp [b2n, c1] at hw1_le ⊢ <;> omega
          · have heq := hw1_eq (by simp [hcls])
            have hb22 : (EdgeColor.only2 == EdgeColor.only2) = true := rfl
            rw [heq]
            cases crossesPart (shoreInc G S A) p1 h <;> simp [b2n, hb22]
        omega
    · by_cases hp2 : 2 ≤ numParts p2
      · -- Case B2: numParts p1 = 1, numParts p2 ≥ 2
        have hsum2_lb := hsum_lb p2 hp2
        have hid2 := shore_cut_sum_identity G S A hloopless hdeg3 hdist hA_indep hA_bdry p2
        rw [hA_cut] at hid2
        have hw_le2 : listSum (List.finRange (m + n)) (shoreWeight G S A p2) ≤
            3 * phi (shoreInc G S A) (shoreCls G S A F1 F2) p1 p2 +
            (List.finRange (m + n)).countP (fun h => shoreCls G S A F1 F2 h == .only1) := by
          have hrhs : 3 * phi (shoreInc G S A) (shoreCls G S A F1 F2) p1 p2 +
              (List.finRange (m + n)).countP (fun h => shoreCls G S A F1 F2 h == .only1) =
              listSum (List.finRange (m + n)) (fun h =>
                3 * b2n (phiPred (shoreInc G S A) (shoreCls G S A F1 F2) p1 p2 h) +
                b2n (shoreCls G S A F1 F2 h == .only1)) := by
            rw [listSum_add, listSum_mul_left, listSum_b2n, listSum_b2n]; rfl
          rw [hrhs]
          apply listSum_le
          intro h _
          have ⟨hw2_le, hw2_eq⟩ := hw_spec p2 h
          unfold phiPred
          cases hcls : shoreCls G S A F1 F2 h
          · cases c2 : crossesPart (shoreInc G S A) p2 h <;>
              simp [b2n, c2] at hw2_le ⊢ <;> omega
          · have heq := hw2_eq (by simp [hcls])
            have hb11 : (EdgeColor.only1 == EdgeColor.only1) = true := rfl
            rw [heq]
            cases crossesPart (shoreInc G S A) p2 h <;> simp [b2n, hb11]
          · cases c2 : crossesPart (shoreInc G S A) p2 h <;>
              simp [b2n, c2] at hw2_le ⊢ <;> omega
        omega
      · -- Case A: both numParts = 1
        omega
  -- Step 5: Invoke Lemma 4, lift to J1, J2 ⊆ G[A], and splice with TB0, TB1.
  have ⟨T1, T2, hT1, hT2, _, _, hT_disj, _, _, hT1_conn, _, hT2_conn, _⟩ :=
    hypergraph_two_tree_packing hk (shoreInc G S A) (shoreCls G S A F1 F2) hcut_cond
  let J1 := trimmedToSubgraph G S A hA_indep T1 F1
  let J2 := trimmedToSubgraph G S A hA_indep T2 F2
  have hJ1_in_A : ∀ e : Fin m, J1.edges e = true → A (G.u e) = true ∧ A (G.v e) = true :=
    trimmedToSubgraph_edges_subset_A hA_indep T1 F1
  have hJ2_in_A : ∀ e : Fin m, J2.edges e = true → A (G.u e) = true ∧ A (G.v e) = true :=
    trimmedToSubgraph_edges_subset_A hA_indep T2 F2
  have hJ1_VA : ∀ e : Fin m, cutEdgesOfTree G A TB0 e = true →
      ∀ v : Fin n, A v = true → isIncident G v e = true → J1.verts v = true :=
    fun e hFe v hAv hinc =>
      trimmedToSubgraph_spans_VA hA_indep T1 F1 ((cutEdgesOfTree_iff G A TB0 e).mp hFe).1 hFe hAv hinc
  have hJ2_VA : ∀ e : Fin m, cutEdgesOfTree G A TB1 e = true →
      ∀ v : Fin n, A v = true → isIncident G v e = true → J2.verts v = true :=
    fun e hFe v hAv hinc =>
      trimmedToSubgraph_spans_VA hA_indep T2 F2 ((cutEdgesOfTree_iff G A TB1 e).mp hFe).1 hFe hAv hinc
  let H1 := spliceSubgraph G A TB0 J1 hJ1_in_A hJ1_VA
  let H2 := spliceSubgraph G A TB1 J2 hJ2_in_A hJ2_VA
  have hsA_term : contractTerminals A S (contractVertex A) = true := by
    have ⟨a, ha⟩ := (setCard_pos_iff (setInter A S)).mp (by omega)
    have ⟨hAa, hSa⟩ := Bool.and_eq_true_iff.mp ha
    exact (contractTerminals_iff A S (contractVertex A)).mpr ⟨a, contractProj_of_mem A hAa, hSa⟩
  apply packing2_of_edgeDisjoint_connected H1 H2
  · exact spliceSubgraph_connected G A TB0 J1
      (trimmedToSubgraph_verts_subset_A hA_indep T1 F1) hJ1_in_A hJ1_VA
      (trimmedToSubgraph_connected G S A hk hloopless hdeg3 hdist hA_indep hA_bdry T1 F1
        (fun t ht => (hT1 t ht).2) hT1_conn)
      hTB0_tree.1 (hTB0_tree.2.2 _ hsA_term)
  · exact spliceSubgraph_connected G A TB1 J2
      (trimmedToSubgraph_verts_subset_A hA_indep T2 F2) hJ2_in_A hJ2_VA
      (trimmedToSubgraph_connected G S A hk hloopless hdeg3 hdist hA_indep hA_bdry T2 F2
        (fun t ht => (hT2 t ht).2) hT2_conn)
      hTB1_tree.1 (hTB1_tree.2.2 _ hsA_term)
  · intro s hs
    unfold H1 spliceSubgraph
    cases hAs : A s
    · simp only [hAs, Bool.false_eq_true, ↓reduceIte]
      exact hTB0_tree.2.2 _ ((contractTerminals_iff A S _).mpr ⟨s, rfl, hs⟩)
    · simp only [hAs, ↓reduceIte]
      exact trimmedToSubgraph_spans_S1 hA_indep T1 F1 s (by simp [setInter, hAs, hs])
  · intro s hs
    unfold H2 spliceSubgraph
    cases hAs : A s
    · simp only [hAs, Bool.false_eq_true, ↓reduceIte]
      exact hTB1_tree.2.2 _ ((contractTerminals_iff A S _).mpr ⟨s, rfl, hs⟩)
    · simp only [hAs, ↓reduceIte]
      exact trimmedToSubgraph_spans_S1 hA_indep T2 F2 s (by simp [setInter, hAs, hs])
  · exact spliceSubgraph_edgeDisjoint G A hJ1_in_A hJ2_in_A hJ1_VA hJ2_VA
      (trimmedToSubgraph_edgeDisjoint G S A F1 F2 hloopless hdeg3 hdist hA_indep hA_bdry
        hF_disj T1 T2 (fun t ht => (hT1 t ht).1) (fun t ht => (hT2 t ht).1) hT_disj)
      hTB_disj

end Kriesell
