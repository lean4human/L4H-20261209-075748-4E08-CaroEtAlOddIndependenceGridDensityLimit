import Mathlib

/-!
Definitions adapted from TrureTuring (Apache-2.0), revision
837f9c718ae0607cf45876459311ba4677717d22.
-/

open Filter Topology

abbrev IntegerGridConjecture28.Vertex (d : ℕ) := Fin d → ℤ

/-- The nearest-neighbor graph on the full integer lattice. -/
def IntegerGridConjecture28.grid (d : ℕ) : SimpleGraph (IntegerGridConjecture28.Vertex d) where
  Adj x y := ∃ i, (y i = x i + 1 ∨ y i = x i - 1) ∧
    ∀ j, j ≠ i → y j = x j
  symm.symm := by
    rintro x y ⟨i, hi, h⟩
    exact ⟨i, by omega, fun j hj => (h j hj).symm⟩
  loopless.irrefl := by
    rintro x ⟨i, hi, _⟩
    omega

/-- An independent set with zero or an odd number of neighbors at each outside vertex. -/
def IntegerGridConjecture28.IsOddIndependent {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsIndepSet S ∧ ∀ x ∉ S, (G.neighborSet x ∩ S).Finite ∧
    ((G.neighborSet x ∩ S).ncard = 0 ∨ Odd (G.neighborSet x ∩ S).ncard)

private def boxPoint {d n : ℕ} (a : IntegerGridConjecture28.Vertex d)
    (t : Fin d → Fin n) : IntegerGridConjecture28.Vertex d :=
  fun i => a i + (t i).val

private theorem boxPoint_injective {d n : ℕ} (a : IntegerGridConjecture28.Vertex d) :
    Function.Injective (boxPoint (n := n) a) := by
  intro t u h
  funext i
  apply Fin.ext
  have he := congrFun h i
  dsimp [boxPoint] at he
  omega

/-- The side-`n` box with arbitrary integer lower corner `a`. -/
noncomputable def IntegerGridConjecture28.box {d : ℕ}
    (a : IntegerGridConjecture28.Vertex d) (n : ℕ) : Finset (IntegerGridConjecture28.Vertex d) :=
  Finset.univ.map ⟨boxPoint (n := n) a, boxPoint_injective a⟩

open scoped Classical in
private noncomputable def selected {V : Type*} (S : Set V) (T : Finset V) : Finset V :=
  T.filter (· ∈ S)

/-- The fraction of selected vertices in the translated box. -/
noncomputable def IntegerGridConjecture28.boxDensity {d : ℕ}
    (S : Set (IntegerGridConjecture28.Vertex d)) (a : IntegerGridConjecture28.Vertex d) (n : ℕ) : ℝ :=
  ((selected S (IntegerGridConjecture28.box a n)).card : ℝ) / (n : ℝ)^d

/-- For each side length, take the supremum over all translations before taking the limsup. -/
noncomputable def IntegerGridConjecture28.upperDensity {d : ℕ}
    (S : Set (IntegerGridConjecture28.Vertex d)) : ℝ :=
  limsup (fun n => ⨆ a : IntegerGridConjecture28.Vertex d, IntegerGridConjecture28.boxDensity S a n)
    atTop

/-- The supremum of the upper densities of all odd-independent sets in dimension `d`. -/
noncomputable def IntegerGridConjecture28.oddGridDensity (d : ℕ) : ℝ :=
  ⨆ S : {S : Set (IntegerGridConjecture28.Vertex d) //
    IntegerGridConjecture28.IsOddIndependent (IntegerGridConjecture28.grid d) S},
    IntegerGridConjecture28.upperDensity S.val

/-- Conjecture 28 of arXiv:2510.01897v1, with dimensions indexed by `n + 1`. -/
def wishpool_target_prop : Prop :=
  Tendsto (fun n : ℕ => IntegerGridConjecture28.oddGridDensity (n + 1)) atTop (𝓝 (1 / 3 : ℝ))
