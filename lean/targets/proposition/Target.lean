import Mathlib

open scoped BigOperators

abbrev DDMOGGeneralizedOrnamentArcs.Vertex (n k : ℕ) := Fin n ⊕ Fin k

/-- The two labeled vertex sets of Definition 4.1. -/
def DDMOGGeneralizedOrnamentArcs.label {n k : ℕ} : Vertex n k → ℤ
  | .inl i => (i.val : ℤ) + 1
  | .inr j => (n : ℤ) + (j.val : ℤ) + 1

open Classical in
/-- The incoming neighbor label sum minus the outgoing neighbor label sum. -/
noncomputable def DDMOGGeneralizedOrnamentArcs.weight {V : Type} [Fintype V]
    (adj : V → V → Prop) (labels : V → ℤ) (v : V) : ℤ :=
  ∑ u, ((if adj u v then labels u else 0) - (if adj v u then labels u else 0))

open Classical in
/-- Restrict the joined orientation to recover the base and the ornament.
The base and the joined graph both carry their given DDM labelings. -/
noncomputable def DDMOGGeneralizedOrnamentArcs.feasibleArcCounts (s k : ℕ) : Set ℕ :=
  {m | ∃ (n : ℕ) (adj : Vertex n k → Vertex n k → Prop),
    Std.Asymm adj ∧
    (∀ i : Fin n,
      weight (fun a b : Fin n => adj (.inl a) (.inl b)) (fun a => (a.val : ℤ) + 1) i = 0) ∧
    (∀ v, weight adj label v = 0) ∧
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => ∃ j : Fin k, adj (.inl i) (.inr j) ∨ adj (.inr j) (.inl i))).card = s ∧
    ((Finset.univ : Finset (Fin k × Fin k)).filter
      (fun e => adj (.inr e.1) (.inr e.2))).card = m}

/-- The proposed minimum on the feasible domain s > 0 and k ≥ 4. -/
def DDMOGGeneralizedOrnamentArcs.minimumArcCount (s k : ℕ) : ℕ :=
  if s = 1 then 4 else if s = 2 then (if k = 4 then 3 else 2) else 0

open DDMOGGeneralizedOrnamentArcs in
def wishpool_target_prop : Prop :=
  ∀ s k : ℕ, 0 < s → 0 < k →
    (k < 4 → feasibleArcCounts s k = ∅) ∧
    (4 ≤ k → IsLeast (feasibleArcCounts s k) (minimumArcCount s k))
