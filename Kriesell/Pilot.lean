/-
  KriesellPilot.lean
  Self-contained Lean 4.37.0 specification and proved combinatorial bridges
  for the Kriesell Steiner Tree Packing prepublication review.

  Toolchain / dependency design:
  - Pure Lean 4 core (`Init` only): ZERO Mathlib imports, ZERO external packages,
    ZERO `sorry`, ZERO custom axioms.
  - Finite vertex sets `V` (cardinality `n`) and finite edge-ID sets `E` (cardinality `m`)
    are represented concretely as `Fin n` and `Fin m`. Any finite types `(V, E)` with
    `|V| = n` and `|E| = m` biject onto `Fin n` and `Fin m`, making every universal
    quantification `∀ n m (G : Multigraph n m)` logically equivalent to the finite-type
    statement in `TARGET.md` while keeping cardinalities completely concrete via
    `List.finRange` and `List.countP`.
  - Parallel edges have distinct identities (`e₁ ≠ e₂ : Fin m` may share endpoints).
  - Loops (`G.u e = G.v e`) are permitted.
  - Undirected symmetry is built into incidence, link adjacency, walks, and cuts.
-/

namespace KriesellPilot

/-! ## 1. Elementary `List.countP` & `Bool` Utilities -/

/-- Convert a Boolean indicator to `0` or `1` in `Nat`. -/
def b2n (b : Bool) : Nat :=
  if b then 1 else 0

theorem countP_cons_b2n {α : Type u} (p : α → Bool) (a : α) (l : List α) :
    (a :: l).countP p = b2n (p a) + l.countP p := by
  unfold b2n
  rw [List.countP_cons]
  cases p a <;> simp <;> omega

theorem length_filter_eq_countP {α : Type u} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = l.countP p
  | [] => rfl
  | a :: l => by
      have ih := length_filter_eq_countP p l
      rw [countP_cons_b2n]
      unfold b2n
      cases h : p a <;> simp [h, ih] <;> omega

theorem countP_map {α : Type u} {β : Type v} (f : α → β) (p : β → Bool) :
    ∀ l : List α, (l.map f).countP p = l.countP (fun a => p (f a))
  | [] => rfl
  | a :: l => by
      have ih := countP_map f p l
      rw [List.map_cons, countP_cons_b2n, countP_cons_b2n, ih]

theorem countP_finRange_getElem {α : Type u} (p : α → Bool) :
    ∀ l : List α,
      (List.finRange l.length).countP (fun i => p (l[i.val]'i.isLt)) = l.countP p
  | [] => rfl
  | a :: l => by
      have ih := countP_finRange_getElem p l
      change (List.finRange (l.length + 1)).countP
        (fun i : Fin (l.length + 1) => p ((a :: l)[i.val]'i.isLt)) = (a :: l).countP p
      rw [List.finRange_succ, countP_cons_b2n, countP_cons_b2n, countP_map]
      exact congrArg (b2n (p a) + ·) ih

theorem countP_filter_of_imp {α : Type u} (p q : α → Bool)
    (himp : ∀ a : α, q a = false → p a = false) :
    ∀ l : List α, (l.filter q).countP p = l.countP p
  | [] => rfl
  | a :: l => by
      have ih := countP_filter_of_imp p q himp l
      cases hq : q a
      · have hp : p a = false := himp a hq
        rw [countP_cons_b2n]
        simp [hq, hp, b2n, ih]
      · simp [hq, countP_cons_b2n, ih]

theorem getElem_mem_list {α : Type u} :
    ∀ (l : List α) (i : Nat) (h : i < l.length), l[i]'h ∈ l
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: l, i + 1, h => List.Mem.tail _ (getElem_mem_list l i (Nat.lt_of_succ_lt_succ h))

theorem mem_filter_pred {α : Type u} {p : α → Bool} {l : List α} {a : α}
    (h : a ∈ l.filter p) : p a = true :=
  (List.mem_filter.mp h).2

/-- Lift a pointwise identity `p₁ + p₂ + 2·p₃ = q₁ + q₂` to `List.countP`. -/
theorem countP_add3_eq_add2 {α : Type u} (p1 p2 p3 q1 q2 : α → Bool)
    (hpt : ∀ a : α, b2n (p1 a) + b2n (p2 a) + 2 * b2n (p3 a) = b2n (q1 a) + b2n (q2 a)) :
    ∀ l : List α,
      l.countP p1 + l.countP p2 + 2 * l.countP p3 = l.countP q1 + l.countP q2
  | [] => by simp
  | a :: l => by
      have ih := countP_add3_eq_add2 p1 p2 p3 q1 q2 hpt l
      have ha := hpt a
      simp only [countP_cons_b2n]
      omega

/-- Lift a pointwise identity `p₁ + p₂ = q₁ + 2·q₂` to `List.countP`. -/
theorem countP_add2_eq_add2_double {α : Type u} (p1 p2 q1 q2 : α → Bool)
    (hpt : ∀ a : α, b2n (p1 a) + b2n (p2 a) = b2n (q1 a) + 2 * b2n (q2 a)) :
    ∀ l : List α,
      l.countP p1 + l.countP p2 = l.countP q1 + 2 * l.countP q2
  | [] => by simp
  | a :: l => by
      have ih := countP_add2_eq_add2_double p1 p2 q1 q2 hpt l
      have ha := hpt a
      simp only [countP_cons_b2n]
      omega

/-! ## 2. Faithful `TARGET.md` Multigraph & Steiner Tree Packing Definitions -/

/-- A finite undirected multigraph on `n` vertices (`Fin n`) and `m` distinct edge IDs (`Fin m`).
Parallel edges are distinct IDs `e₁ ≠ e₂` with the same unordered endpoint pair;
loops (`u e = v e`) are explicitly permitted.
The endpoint projections `u, v` carry no direction: incidence, link adjacency, walks,
and cuts are all defined symmetrically in `u` and `v`. -/
structure Multigraph (n m : Nat) where
  u : Fin m → Fin n
  v : Fin m → Fin n

namespace Multigraph

/-- Undirected link predicate: edge `e` joins `x` and `y` in either order. -/
def isLink {n m : Nat} (G : Multigraph n m) (e : Fin m) (x y : Fin n) : Prop :=
  (G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x)

/-- Loop test: `true` iff both endpoints of edge `e` coincide. -/
def isLoop {n m : Nat} (G : Multigraph n m) (e : Fin m) : Bool :=
  G.u e == G.v e

/-- Edge `e` crosses the cut `(X, Xᶜ)` iff exactly one endpoint lies in `X`.
Symmetric in `G.u e` and `G.v e`; loops automatically evaluate to `false`. -/
def crosses {n m : Nat} (G : Multigraph n m) (X : Fin n → Bool) (e : Fin m) : Bool :=
  X (G.u e) != X (G.v e)

/-- The list of distinct edge IDs crossing the cut `(X, Xᶜ)`. -/
def cutEdges {n m : Nat} (G : Multigraph n m) (X : Fin n → Bool) : List (Fin m) :=
  (List.finRange m).filter (G.crosses X)

/-- Cut size `|δ_G(X)|`, counting distinct edge IDs with one endpoint in `X` and one outside `X`. -/
def cutSize {n m : Nat} (G : Multigraph n m) (X : Fin n → Bool) : Nat :=
  (List.finRange m).countP (G.crosses X)

/-- Edge `e` has one endpoint in `A` and the other in `B` (undirectedly).
When `A` and `B` are disjoint, this is the exact indicator of `E_G(A, B)`. -/
def crossesBetween {n m : Nat} (G : Multigraph n m) (A B : Fin n → Bool) (e : Fin m) : Bool :=
  (A (G.u e) && B (G.v e)) || (B (G.u e) && A (G.v e))

/-- Number of edges with one endpoint in `A` and the other in `B`. -/
def crossEdges {n m : Nat} (G : Multigraph n m) (A B : Fin n → Bool) : Nat :=
  (List.finRange m).countP (G.crossesBetween A B)

theorem cutEdges_length_eq_cutSize {n m : Nat} (G : Multigraph n m) (X : Fin n → Bool) :
    (G.cutEdges X).length = G.cutSize X :=
  length_filter_eq_countP (G.crosses X) (List.finRange m)

end Multigraph

/-- Nonempty subset predicate on `Fin n`. -/
def NonemptySet {n : Nat} (S : Fin n → Bool) : Prop :=
  ∃ s : Fin n, S s = true

/-- A cut `(X, Xᶜ)` separates terminals `S` (has at least one terminal on each shore). -/
def IsTerminalCut {n : Nat} (S X : Fin n → Bool) : Prop :=
  (∃ s : Fin n, S s = true ∧ X s = true) ∧
  (∃ t : Fin n, S t = true ∧ X t = false)

/-- Local terminal edge-connectivity `λ_G(S) ≥ L`:
every cut with terminals on both shores contains at least `L` edges. -/
def TermEdgeConnAtLeast {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool) (L : Nat) : Prop :=
  ∀ X : Fin n → Bool, IsTerminalCut S X → L ≤ G.cutSize X

/-- A subgraph of `G`: subsets of vertices and edge IDs closed under incidence. -/
structure Subgraph {n m : Nat} (G : Multigraph n m) where
  verts : Fin n → Bool
  edges : Fin m → Bool
  u_mem : ∀ e : Fin m, edges e = true → verts (G.u e) = true
  v_mem : ∀ e : Fin m, edges e = true → verts (G.v e) = true

/-- Undirected walks inside a subgraph `H`, recording each traversed edge ID. -/
inductive Walk {n m : Nat} {G : Multigraph n m} (H : Subgraph G) : Fin n → Fin n → Type where
  | nil {x : Fin n} (hx : H.verts x = true) : Walk H x x
  | cons {x y z : Fin n} (e : Fin m)
      (he : H.edges e = true)
      (hlink : G.isLink e x y)
      (rest : Walk H y z) : Walk H x z

/-- Sequence of edge IDs traversed by a walk. -/
def Walk.edgeList {n m : Nat} {G : Multigraph n m} {H : Subgraph G} {x y : Fin n} :
    Walk H x y → List (Fin m)
  | .nil _ => []
  | .cons e _ _ rest => e :: rest.edgeList

/-- Self-contained duplicate-free list predicate. -/
inductive NoDup {α : Type u} : List α → Prop where
  | nil : NoDup []
  | cons {a : α} {l : List α} : a ∉ l → NoDup l → NoDup (a :: l)

/-- `H` is connected (nonempty vertex set, every pair joined by a walk in `H`). -/
def Subgraph.IsConnected {n m : Nat} {G : Multigraph n m} (H : Subgraph G) : Prop :=
  NonemptySet H.verts ∧
  ∀ x y : Fin n, H.verts x = true → H.verts y = true → Nonempty (Walk H x y)

/-- `H` is acyclic: no nonempty closed trail (closed walk with distinct edge IDs).
This forbids length-1 cycles (loops), length-2 cycles (parallel digons), and all
cycles of length `≥ 3`, while permitting harmless edge backtracking (`[e, e]`). -/
def Subgraph.IsAcyclic {n m : Nat} {G : Multigraph n m} (H : Subgraph G) : Prop :=
  ∀ (x : Fin n) (w : Walk H x x), NoDup w.edgeList → w.edgeList = []

/-- An `S`-Steiner tree in `G`: a connected, acyclic subgraph whose vertex set contains `S`.
Additional non-terminal vertices are permitted. -/
def IsSteinerTree {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool) (T : Subgraph G) : Prop :=
  T.IsConnected ∧ T.IsAcyclic ∧ (∀ s : Fin n, S s = true → T.verts s = true)

/-- Existence of `k` pairwise edge-disjoint `S`-Steiner trees in `G`.
Indexed by `Fin k` so that for a singleton `S`, `k` copies of the trivial 1-vertex 0-edge tree
are permitted (matching `TARGET.md`), while trees may share vertices and use vertices outside `S`. -/
def HasSteinerTreePacking {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool) (k : Nat) : Prop :=
  ∃ T : Fin k → Subgraph G,
    (∀ i : Fin k, IsSteinerTree G S (T i)) ∧
    (∀ i j : Fin k, i ≠ j → ∀ e : Fin m, (T i).edges e = true → (T j).edges e = false)

/-! ## 3. Exact Thresholds & Top-Level Claim Statements (`TARGET.md`) -/

/-- Claim A connectivity threshold (`k = 2`). -/
def L_A : Nat := 6

/-- Smallest odd natural number `≥ x`. -/
def smallestOddGe (x : Nat) : Nat :=
  2 * (x / 2) + 1

/-- Smallest odd natural number `≥ num / den` (for `den > 0`), via exact integer ceiling. -/
def smallestOddGeDiv (num den : Nat) : Nat :=
  smallestOddGe ((num + den - 1) / den)

/-- Claim B connectivity threshold: smallest odd integer `≥ 5k`. -/
def L_B (k : Nat) : Nat :=
  smallestOddGe (5 * k)

/-- Claim C connectivity threshold: smallest odd integer `≥ 124k / 25`. -/
def L_C (k : Nat) : Nat :=
  smallestOddGeDiv (124 * k) 25

/-- Parametric Steiner tree packing statement for `(k, L)`. -/
def SteinerPackingStmt (k L : Nat) : Prop :=
  ∀ (n m : Nat) (G : Multigraph n m) (S : Fin n → Bool),
    NonemptySet S → TermEdgeConnAtLeast G S L → HasSteinerTreePacking G S k

/-- Claim A (`TARGET.md`): `k = 2` and `L = 6`. -/
def ClaimA_Stmt : Prop :=
  SteinerPackingStmt 2 L_A

/-- Claim B (`TARGET.md`): each integer `k ≥ 3` and `L` the smallest odd integer `≥ 5k`. -/
def ClaimB_Stmt : Prop :=
  ∀ k : Nat, 3 ≤ k → SteinerPackingStmt k (L_B k)

/-- Claim C (`TARGET.md`): each integer `k ≥ 3` and `L` the smallest odd integer `≥ 124k / 25`. -/
def ClaimC_Stmt : Prop :=
  ∀ k : Nat, 3 ≤ k → SteinerPackingStmt k (L_C k)

/-! ## 4. Proved Bridge 1: Two-Way Specification Sanity & Threshold Theorems -/

/-- The trivial 1-vertex, 0-edge subgraph consisting solely of vertex `s`. -/
def trivialTree {n m : Nat} (G : Multigraph n m) (s : Fin n) : Subgraph G where
  verts := fun x => x == s
  edges := fun _ => false
  u_mem := fun _ h => by cases h
  v_mem := fun _ h => by cases h

/-- Sanity Theorem 1 (`TARGET.md` singleton clause):
When `S = {s}` is a singleton, `HasSteinerTreePacking G S k` holds for EVERY `k : Nat`
via `k` copies of the trivial 1-vertex 0-edge tree. -/
theorem singleton_packing {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (s : Fin n) (hs : ∀ x : Fin n, S x = true ↔ x = s) (k : Nat) :
    HasSteinerTreePacking G S k := by
  refine ⟨fun _ => trivialTree G s, ?_, ?_⟩
  · intro _
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨s, by simp [trivialTree]⟩, ?_⟩
      intro x y hx hy
      have hxs : x = s := by
        simp [trivialTree] at hx
        exact hx
      have hys : y = s := by
        simp [trivialTree] at hy
        exact hy
      subst hxs
      subst hys
      exact ⟨Walk.nil hx⟩
    · intro x w _
      cases w with
      | nil _ => rfl
      | cons _ he _ _ => cases he
    · intro x hx
      have hxs : x = s := (hs x).mp hx
      subst hxs
      simp [trivialTree]
  · intro _ _ _ _ he
    cases he

/-- Loops never cross any cut. -/
theorem loop_not_crosses {n m : Nat} (G : Multigraph n m) (X : Fin n → Bool) (e : Fin m)
    (hloop : G.isLoop e = true) :
    G.crosses X e = false := by
  unfold Multigraph.isLoop at hloop
  unfold Multigraph.crosses
  have heq : G.u e = G.v e := beq_iff_eq.mp hloop
  rw [heq]
  cases X (G.v e) <;> rfl

/-- The list of non-loop edge IDs of `G`. -/
def nonLoopIds {n m : Nat} (G : Multigraph n m) : List (Fin m) :=
  (List.finRange m).filter (fun e => !G.isLoop e)

/-- Loop-deleted multigraph `G'`, retaining all non-loop edges with distinct IDs. -/
def deleteLoops {n m : Nat} (G : Multigraph n m) : Multigraph n (nonLoopIds G).length where
  u := fun i => G.u ((nonLoopIds G)[i.val]'i.isLt)
  v := fun i => G.v ((nonLoopIds G)[i.val]'i.isLt)

/-- `deleteLoops G` has no loops. -/
theorem deleteLoops_loopless {n m : Nat} (G : Multigraph n m)
    (i : Fin (nonLoopIds G).length) :
    (deleteLoops G).isLoop i = false := by
  have hmem : (nonLoopIds G)[i.val]'i.isLt ∈
      (List.finRange m).filter (fun e => !G.isLoop e) :=
    getElem_mem_list (nonLoopIds G) i.val i.isLt
  have hpred : (!G.isLoop ((nonLoopIds G)[i.val]'i.isLt)) = true :=
    mem_filter_pred (p := fun e => !G.isLoop e) hmem
  change G.isLoop ((nonLoopIds G)[i.val]'i.isLt) = false
  cases h : G.isLoop ((nonLoopIds G)[i.val]'i.isLt)
  · rfl
  · rw [h] at hpred
    cases hpred

/-- Sanity Theorem 2 (Loop-Cut Invariance):
Deleting all loops preserves every cut size identically. -/
theorem loop_cut_size_invariant {n m : Nat} (G : Multigraph n m) (X : Fin n → Bool) :
    (deleteLoops G).cutSize X = G.cutSize X := by
  unfold Multigraph.cutSize deleteLoops Multigraph.crosses
  rw [countP_finRange_getElem (fun e => X (G.u e) != X (G.v e)) (nonLoopIds G)]
  unfold nonLoopIds
  apply countP_filter_of_imp
  intro e he
  have hloop : G.isLoop e = true := by
    cases h : G.isLoop e
    · rw [h] at he; cases he
    · rfl
  exact loop_not_crosses G X e hloop

/-- Deleting all loops preserves `TermEdgeConnAtLeast G S L` in both directions. -/
theorem loop_cut_invariant {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool) (L : Nat) :
    TermEdgeConnAtLeast (deleteLoops G) S L ↔ TermEdgeConnAtLeast G S L := by
  constructor
  · intro h X hX
    rw [← loop_cut_size_invariant G X]
    exact h X hX
  · intro h X hX
    rw [loop_cut_size_invariant G X]
    exact h X hX

/-! ### Exact Threshold Theorems for `L_B` and `L_C` -/

theorem L_B_odd (k : Nat) : L_B k % 2 = 1 := by
  unfold L_B smallestOddGe; omega

theorem L_B_ge (k : Nat) : 5 * k ≤ L_B k := by
  unfold L_B smallestOddGe; omega

theorem L_B_min (k y : Nat) (hodd : y % 2 = 1) (hge : 5 * k ≤ y) : L_B k ≤ y := by
  unfold L_B smallestOddGe; omega

theorem L_C_odd (k : Nat) : L_C k % 2 = 1 := by
  unfold L_C smallestOddGeDiv smallestOddGe; omega

theorem L_C_ge (k : Nat) : 124 * k ≤ 25 * L_C k := by
  unfold L_C smallestOddGeDiv smallestOddGe; omega

theorem L_C_min (k y : Nat) (hodd : y % 2 = 1) (hge : 124 * k ≤ 25 * y) : L_C k ≤ y := by
  unfold L_C smallestOddGeDiv smallestOddGe; omega

theorem L_C_le_L_B (k : Nat) (_hk : 3 ≤ k) : L_C k ≤ L_B k := by
  have h1 := L_B_odd k
  have h2 := L_B_ge k
  apply L_C_min k (L_B k) h1
  omega

theorem L_C_eq_L_B_small_odd (k : Nat) (hodd : k % 2 = 1) (hk : k ≤ 49) : L_C k = L_B k := by
  unfold L_C L_B smallestOddGeDiv smallestOddGe; omega

theorem L_C_eq_L_B_small_even (k : Nat) (heven : k % 2 = 0) (hk : k ≤ 24) : L_C k = L_B k := by
  unfold L_C L_B smallestOddGeDiv smallestOddGe; omega

theorem L_C_lt_5k_even (k : Nat) (heven : k % 2 = 0) (hk : 26 ≤ k) : L_C k < 5 * k := by
  unfold L_C smallestOddGeDiv smallestOddGe; omega

theorem L_C_lt_5k_odd (k : Nat) (hodd : k % 2 = 1) (hk : 51 ≤ k) : L_C k < 5 * k := by
  unfold L_C smallestOddGeDiv smallestOddGe; omega

/-- Exact boundary values of `L_B` and `L_C` at `k = 3, 4, 24, 25, 26, 49, 50, 51`. -/
theorem L_B_boundary_values :
    L_B 3 = 15 ∧ L_B 4 = 21 ∧ L_B 24 = 121 ∧ L_B 25 = 125 ∧
    L_B 26 = 131 ∧ L_B 49 = 245 ∧ L_B 50 = 251 ∧ L_B 51 = 255 := by
  decide

theorem L_C_boundary_values :
    L_C 3 = 15 ∧ L_C 4 = 21 ∧ L_C 24 = 121 ∧ L_C 25 = 125 ∧
    L_C 26 = 129 ∧ L_C 49 = 245 ∧ L_C 50 = 249 ∧ L_C 51 = 253 := by
  decide

/-! ## 5. Proved Bridge 2: Exact Multigraph Cut Submodularity & Posimodularity -/

/-- Set operations on Boolean vertex subsets `Fin n → Bool`. -/
def setInter {n : Nat} (X Y : Fin n → Bool) : Fin n → Bool := fun x => X x && Y x
def setUnion {n : Nat} (X Y : Fin n → Bool) : Fin n → Bool := fun x => X x || Y x
def setDiff  {n : Nat} (X Y : Fin n → Bool) : Fin n → Bool := fun x => X x && !Y x
def setCompl {n : Nat} (X : Fin n → Bool)   : Fin n → Bool := fun x => !X x

/-- Pointwise 16-case truth-table identity for cut submodularity. -/
theorem submod_bool_id (xu xv yu yv : Bool) :
    b2n ((xu && yu) != (xv && yv)) +
    b2n ((xu || yu) != (xv || yv)) +
    2 * b2n (((xu && !yu) && (yv && !xv)) || ((yu && !xu) && (xv && !yv))) =
    b2n (xu != xv) + b2n (yu != yv) := by
  cases xu <;> cases xv <;> cases yu <;> cases yv <;> rfl

/-- Pointwise 16-case truth-table identity for cut posimodularity. -/
theorem posimod_bool_id (xu xv yu yv : Bool) :
    b2n ((xu && !yu) != (xv && !yv)) +
    b2n ((yu && !xu) != (yv && !xv)) +
    2 * b2n (((xu && yu) && !(xv || yv)) || (!(xu || yu) && (xv && yv))) =
    b2n (xu != xv) + b2n (yu != yv) := by
  cases xu <;> cases xv <;> cases yu <;> cases yv <;> rfl

/-- Pointwise 16-case truth-table identity for splitting `X` into `X ∩ Y` and `X \ Y`. -/
theorem partition_bool_id (xu xv yu yv : Bool) :
    b2n ((xu && yu) != (xv && yv)) +
    b2n ((xu && !yu) != (xv && !yv)) =
    b2n (xu != xv) +
    2 * b2n (((xu && yu) && (xv && !yv)) || ((xu && !yu) && (xv && yv))) := by
  cases xu <;> cases xv <;> cases yu <;> cases yv <;> rfl

/-- Exact Multigraph Cut Submodularity Identity:
`|δ(X ∩ Y)| + |δ(X ∪ Y)| + 2·|E(X \ Y, Y \ X)| = |δ(X)| + |δ(Y)|`. -/
theorem cut_submodularity {n m : Nat} (G : Multigraph n m) (X Y : Fin n → Bool) :
    G.cutSize (setInter X Y) + G.cutSize (setUnion X Y) +
      2 * G.crossEdges (setDiff X Y) (setDiff Y X) =
    G.cutSize X + G.cutSize Y := by
  unfold Multigraph.cutSize Multigraph.crossEdges
  apply countP_add3_eq_add2
  intro e
  exact submod_bool_id (X (G.u e)) (X (G.v e)) (Y (G.u e)) (Y (G.v e))

/-- Exact Multigraph Cut Posimodularity Identity:
`|δ(X \ Y)| + |δ(Y \ X)| + 2·|E(X ∩ Y, (X ∪ Y)ᶜ)| = |δ(X)| + |δ(Y)|`. -/
theorem cut_posimodularity {n m : Nat} (G : Multigraph n m) (X Y : Fin n → Bool) :
    G.cutSize (setDiff X Y) + G.cutSize (setDiff Y X) +
      2 * G.crossEdges (setInter X Y) (setCompl (setUnion X Y)) =
    G.cutSize X + G.cutSize Y := by
  unfold Multigraph.cutSize Multigraph.crossEdges
  apply countP_add3_eq_add2
  intro e
  exact posimod_bool_id (X (G.u e)) (X (G.v e)) (Y (G.u e)) (Y (G.v e))

/-- Exact Partition-Additivity Identity for `X = (X ∩ Y) ⊔ (X \ Y)`:
`|δ(X ∩ Y)| + |δ(X \ Y)| = |δ(X)| + 2·|E(X ∩ Y, X \ Y)|`. -/
theorem cut_partition_add {n m : Nat} (G : Multigraph n m) (X Y : Fin n → Bool) :
    G.cutSize (setInter X Y) + G.cutSize (setDiff X Y) =
    G.cutSize X + 2 * G.crossEdges (setInter X Y) (setDiff X Y) := by
  unfold Multigraph.cutSize Multigraph.crossEdges
  apply countP_add2_eq_add2_double
  intro e
  exact partition_bool_id (X (G.u e)) (X (G.v e)) (Y (G.u e)) (Y (G.v e))

/-- Terminal-Cut Uncrossing Dichotomy:
For any two `S`-separating cuts `A, B`, either both `A ∩ B` and `A ∪ B` separate `S`,
or both `A \ B` and `B \ A` separate `S`. -/
theorem terminal_cut_uncrossing {n : Nat} (S A B : Fin n → Bool)
    (hA : IsTerminalCut S A) (hB : IsTerminalCut S B) :
    (IsTerminalCut S (setInter A B) ∧ IsTerminalCut S (setUnion A B)) ∨
    (IsTerminalCut S (setDiff A B)  ∧ IsTerminalCut S (setDiff B A)) := by
  have ⟨⟨sA, hsA, hAsA⟩, ⟨tA, htA, hAtA⟩⟩ := hA
  have ⟨⟨sB, hsB, hBsB⟩, ⟨tB, htB, hBtB⟩⟩ := hB
  cases hBsA : B sA
  · -- sA ∈ A \ B
    cases hAsB : A sB
    · -- sB ∈ B \ A
      right
      exact ⟨⟨⟨sA, hsA, by simp [setDiff, hAsA, hBsA]⟩,
              ⟨sB, hsB, by simp [setDiff, hAsB, hBsB]⟩⟩,
             ⟨⟨sB, hsB, by simp [setDiff, hAsB, hBsB]⟩,
              ⟨sA, hsA, by simp [setDiff, hAsA, hBsA]⟩⟩⟩
    · -- sB ∈ A ∩ B
      cases hBtA : B tA
      · -- tA ∈ (A ∪ B)ᶜ
        left
        exact ⟨⟨⟨sB, hsB, by simp [setInter, hAsB, hBsB]⟩,
                ⟨tA, htA, by simp [setInter, hAtA, hBtA]⟩⟩,
               ⟨⟨sB, hsB, by simp [setUnion, hAsB, hBsB]⟩,
                ⟨tA, htA, by simp [setUnion, hAtA, hBtA]⟩⟩⟩
      · -- tA ∈ B \ A
        right
        exact ⟨⟨⟨sA, hsA, by simp [setDiff, hAsA, hBsA]⟩,
                ⟨tA, htA, by simp [setDiff, hAtA, hBtA]⟩⟩,
               ⟨⟨tA, htA, by simp [setDiff, hAtA, hBtA]⟩,
                ⟨sA, hsA, by simp [setDiff, hAsA, hBsA]⟩⟩⟩
  · -- sA ∈ A ∩ B
    cases hBtA : B tA
    · -- tA ∈ (A ∪ B)ᶜ
      left
      exact ⟨⟨⟨sA, hsA, by simp [setInter, hAsA, hBsA]⟩,
              ⟨tA, htA, by simp [setInter, hAtA, hBtA]⟩⟩,
             ⟨⟨sA, hsA, by simp [setUnion, hAsA, hBsA]⟩,
              ⟨tA, htA, by simp [setUnion, hAtA, hBtA]⟩⟩⟩
    · -- tA ∈ B \ A
      cases hAtB : A tB
      · -- tB ∈ (A ∪ B)ᶜ
        left
        exact ⟨⟨⟨sA, hsA, by simp [setInter, hAsA, hBsA]⟩,
                ⟨tB, htB, by simp [setInter, hAtB, hBtB]⟩⟩,
               ⟨⟨sA, hsA, by simp [setUnion, hAsA, hBsA]⟩,
                ⟨tB, htB, by simp [setUnion, hAtB, hBtB]⟩⟩⟩
      · -- tB ∈ A \ B
        right
        exact ⟨⟨⟨tB, htB, by simp [setDiff, hAtB, hBtB]⟩,
                ⟨tA, htA, by simp [setDiff, hAtA, hBtA]⟩⟩,
               ⟨⟨tA, htA, by simp [setDiff, hAtA, hBtA]⟩,
                ⟨tB, htB, by simp [setDiff, hAtB, hBtB]⟩⟩⟩

/-! ## 6. Proved Bridge 3: Lemma 3.1(1) Odd-Cut Terminal Non-Crossing Theorem -/

/-- Lemma 3.1(1) — Odd-Cut Terminal Non-Crossing Theorem:
For any finite multigraph `G`, terminal set `S`, odd integer `L` with `λ_G(S) ≥ L`,
and any two tight `L`-cuts `A, B` (`|δ(A)| = |δ(B)| = L`), it is impossible for all four
Venn regions `A ∩ B`, `A \ B`, `B \ A`, and `(A ∪ B)ᶜ` to intersect `S`.

Proof structure:
1. Submodularity + `TermEdgeConnAtLeast` on `A ∩ B` and `A ∪ B` forces `|δ(A ∩ B)| = L`.
2. Posimodularity + `TermEdgeConnAtLeast` on `A \ B` and `B \ A` forces `|δ(A \ B)| = L`.
3. `cut_partition_add` gives `L + L = L + 2·|E(A ∩ B, A \ B)|`, i.e. `2·|E(A ∩ B, A \ B)| = L`,
   contradicting `L % 2 = 1`. -/
theorem odd_cut_terminal_noncrossing {n m : Nat}
    (G : Multigraph n m) (S : Fin n → Bool) (L : Nat)
    (hodd : L % 2 = 1)
    (hconn : TermEdgeConnAtLeast G S L)
    (A B : Fin n → Bool)
    (hA : G.cutSize A = L)
    (hB : G.cutSize B = L)
    (h11 : ∃ s : Fin n, S s = true ∧ A s = true ∧ B s = true)
    (h10 : ∃ s : Fin n, S s = true ∧ A s = true ∧ B s = false)
    (h01 : ∃ s : Fin n, S s = true ∧ A s = false ∧ B s = true)
    (h00 : ∃ s : Fin n, S s = true ∧ A s = false ∧ B s = false) :
    False := by
  have ⟨s11, hs11, hA11, hB11⟩ := h11
  have ⟨s10, hs10, hA10, hB10⟩ := h10
  have ⟨s01, hs01, hA01, hB01⟩ := h01
  have ⟨s00, hs00, hA00, hB00⟩ := h00
  have hcut_inter : L ≤ G.cutSize (setInter A B) := by
    apply hconn
    exact ⟨⟨s11, hs11, by simp [setInter, hA11, hB11]⟩,
           ⟨s00, hs00, by simp [setInter, hA00, hB00]⟩⟩
  have hcut_union : L ≤ G.cutSize (setUnion A B) := by
    apply hconn
    exact ⟨⟨s11, hs11, by simp [setUnion, hA11, hB11]⟩,
           ⟨s00, hs00, by simp [setUnion, hA00, hB00]⟩⟩
  have hcut_diffAB : L ≤ G.cutSize (setDiff A B) := by
    apply hconn
    exact ⟨⟨s10, hs10, by simp [setDiff, hA10, hB10]⟩,
           ⟨s01, hs01, by simp [setDiff, hA01, hB01]⟩⟩
  have hcut_diffBA : L ≤ G.cutSize (setDiff B A) := by
    apply hconn
    exact ⟨⟨s01, hs01, by simp [setDiff, hA01, hB01]⟩,
           ⟨s10, hs10, by simp [setDiff, hA10, hB10]⟩⟩
  have hsub  := cut_submodularity G A B
  have hpos  := cut_posimodularity G A B
  have hpart := cut_partition_add G A B
  omega

/-! ## 7. Proved Bridge 4: Lemma 3.4 Sharp 3-Port Child Atom Threshold -/

/-- Lemma 3.4 Sufficiency (3-Port Child Atom Bridge Feasibility at `f_0 ≥ k - 2`):
In a 3-port child atom on `{0, 1, 2}` (parent port `0`, child ports `1, 2`) with:
- `e_01, e_02, e_12`: counts of 2-edges `{0,1}, {0,2}, {1,2}`,
- `t`: count of 3-edges `{0,1,2}`,
- `d(0) = e_01 + e_02 + t = L`, `d(1) = e_01 + e_12 + t ≥ L`, `d(2) = e_02 + e_12 + t ≥ L`,
- `f_01 ≤ e_01`, `f_02 ≤ e_02`, `f_t ≤ t`: unused edges at port `0` with `f_0 = f_01 + f_02 + f_t ≥ k - 2`,
- `k_1 ≤ e_01 - f_01` and `k_2 ≤ e_02 - f_02`: trees needing a `{1,2}` bridge
  (with `k_0 = k_1 + k_2 ≤ k`, and `k_0 ≤ k - 1` whenever at least one 3-edge is used, `f_t < t`),
the available `{1,2}` bridge supply `e_12 + f_t` is always at least `k_0 = k_1 + k_2`. -/
theorem three_port_threshold_sufficient
    (k L e_01 e_02 e_12 t f_01 f_02 f_t k_1 k_2 : Nat)
    (hL : 2 * k - 1 ≤ L)
    (hd0 : e_01 + e_02 + t = L)
    (hd1 : L ≤ e_01 + e_12 + t)
    (hd2 : L ≤ e_02 + e_12 + t)
    (hf01 : f_01 ≤ e_01)
    (hf02 : f_02 ≤ e_02)
    (hft : f_t ≤ t)
    (hf0 : k - 2 ≤ f_01 + f_02 + f_t)
    (hk1 : k_1 ≤ e_01 - f_01)
    (hk2 : k_2 ≤ e_02 - f_02)
    (hk0 : k_1 + k_2 ≤ k)
    (hut : f_t < t → k_1 + k_2 ≤ k - 1) :
    k_1 + k_2 ≤ e_12 + f_t := by
  cases Nat.lt_or_ge f_t t with
  | inl hlt =>
    have := hut hlt
    omega
  | inr hge =>
    omega

/-- Lemma 3.4 Unused-Edge Preservation at Child Ports `1` and `2`:
For all `k ≥ 3` and `L ≥ 4k - 5`, given `f_0 ≥ k - 2` and `p_3 + r_3 = t - f_t`
(where `p_3` trees receive a 3-edge so `p_3 + k_1 + k_2 ≤ k` and `r_3` is the excess used 3-edge count),
there exists a split `r_3 = r31 + r32` guaranteeing at least `k - 2` unused edges simultaneously
at child port `1` (`f_01 + (e_12 + f_t - (k_1 + k_2)) + r32 ≥ k - 2`) and
at child port `2` (`f_02 + (e_12 + f_t - (k_1 + k_2)) + r31 ≥ k - 2`). -/
theorem three_port_child_unused_allocation
    (k L e_01 e_02 e_12 t f_01 f_02 f_t k_1 k_2 p_3 r_3 : Nat)
    (hk : 3 ≤ k)
    (hL : 4 * k - 5 ≤ L)
    (hd0 : e_01 + e_02 + t = L)
    (hd1 : L ≤ e_01 + e_12 + t)
    (hd2 : L ≤ e_02 + e_12 + t)
    (hf01 : f_01 ≤ e_01)
    (hf02 : f_02 ≤ e_02)
    (hft : f_t ≤ t)
    (hf0 : k - 2 ≤ f_01 + f_02 + f_t)
    (hk1 : k_1 ≤ e_01 - f_01)
    (hk2 : k_2 ≤ e_02 - f_02)
    (hpk : p_3 + (k_1 + k_2) ≤ k)
    (hpr : p_3 + r_3 = t - f_t)
    (hut : f_t < t → k_1 + k_2 ≤ k - 1) :
    ∃ r31 r32 : Nat,
      r31 + r32 = r_3 ∧
      k - 2 ≤ f_01 + (e_12 + f_t - (k_1 + k_2)) + r32 ∧
      k - 2 ≤ f_02 + (e_12 + f_t - (k_1 + k_2)) + r31 := by
  have hbridge : k_1 + k_2 ≤ e_12 + f_t :=
    three_port_threshold_sufficient k L e_01 e_02 e_12 t f_01 f_02 f_t k_1 k_2
      (by omega) hd0 hd1 hd2 hf01 hf02 hft hf0 hk1 hk2 (by omega) hut
  let B : Nat := f_02 + (e_12 + f_t - (k_1 + k_2))
  let r31 : Nat := if B < k - 2 then (k - 2) - B else 0
  let r32 : Nat := r_3 - r31
  refine ⟨r31, r32, ?_, ?_, ?_⟩ <;> dsimp [r31, r32, B] <;> split <;> omega

/-- Lemma 3.4 Sharpness Counterexample at `f_0 = k - 3`:
For EVERY `k ≥ 3` and `L ≥ 2k - 3` (hence for every `L ≥ 4k - 5` and every `L ≥ 5k`),
the explicit configuration
  `e_01 = e_02 = e_12 = k - 2`, `f_01 = k - 3`, `f_02 = 0`, `f_t = 0`,
  `t = L - 2(k - 2)`, `k_1 = 1`, `k_2 = k - 2` (`k_0 = k - 1`)
satisfies all 3-port degree, cut, and tree-count constraints with `f_0 = k - 3`,
yet strictly violates bridge feasibility: `e_12 + f_t = k - 2 < k - 1 = k_0`. -/
theorem three_port_threshold_sharp_counterexample
    (k L : Nat) (hk : 3 ≤ k) (hL : 2 * k - 3 ≤ L) :
    ∃ e_01 e_02 e_12 t f_01 f_02 f_t k_1 k_2 : Nat,
      e_01 = k - 2 ∧
      e_02 = k - 2 ∧
      e_12 = k - 2 ∧
      f_01 = k - 3 ∧
      f_02 = 0 ∧
      f_t = 0 ∧
      e_01 + e_02 + t = L ∧
      L ≤ e_01 + e_12 + t ∧
      L ≤ e_02 + e_12 + t ∧
      f_01 ≤ e_01 ∧
      f_02 ≤ e_02 ∧
      f_t ≤ t ∧
      f_01 + f_02 + f_t = k - 3 ∧
      k_1 ≤ e_01 - f_01 ∧
      k_2 ≤ e_02 - f_02 ∧
      k_1 + k_2 = k - 1 ∧
      f_t < t ∧
      e_12 + f_t < k_1 + k_2 := by
  refine ⟨k - 2, k - 2, k - 2, L - 2 * (k - 2), k - 3, 0, 0, 1, k - 2,
    rfl, rfl, rfl, rfl, rfl, rfl,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

end KriesellPilot
