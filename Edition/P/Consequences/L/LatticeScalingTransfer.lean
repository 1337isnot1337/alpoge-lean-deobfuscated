/- Reading edition
Shows scaling a period pair by a nonzero complex u rescales the lattice, ℘, ℘′, g2 and g3
by the expected powers of u, using a reindexing equivalence of lattice sums.
-/

module
public import P.Consequences.U.UniformizationAndGaloisStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion

namespace LatticeScaling

theorem linear_independent_scaled_periods (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    LinearIndependent ℝ ![u * L.ω₁, u * L.ω₂] := by
  have hinj : Function.Injective ((LinearMap.mulLeft ℂ u).restrictScalars ℝ) := by
    intro a b h
    simpa [hu] using h
  have h := L.indep.map' ((LinearMap.mulLeft ℂ u).restrictScalars ℝ) (LinearMap.ker_eq_bot.mpr hinj)
  convert h using 1
  ext i
  fin_cases i <;> simp

noncomputable def scalePeriodPair (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) : PeriodPair :=
  ⟨u * L.ω₁, u * L.ω₂, linear_independent_scaled_periods L hu⟩

theorem mem_scaled_lattice_iff (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    z ∈ (scalePeriodPair L hu).lattice ↔ u⁻¹ * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, scalePeriodPair]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    have : z = u * (u⁻¹ * z) := by field_simp
    rw [this, ← h]; ring

noncomputable def scaledLatticeEquiv (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    L.lattice ≃ (scalePeriodPair L hu).lattice where
  toFun l := ⟨u * l, (mem_scaled_lattice_iff L hu _).mpr (by simp [hu])⟩
  invFun l := ⟨u⁻¹ * l, (mem_scaled_lattice_iff L hu _).mp l.2⟩
  left_inv l := by ext; simp [hu]
  right_inv l := by ext; simp [hu]

theorem tsum_scaled_lattice (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) (f : ℂ → ℂ) :
    ∑' l : (scalePeriodPair L hu).lattice, f l = ∑' l : L.lattice, f (u * l) :=
  ((scaledLatticeEquiv L hu).tsum_eq (fun l => f l)).symm

end LatticeScaling

open LatticeScaling in
theorem scaling_transfer_holds : LatticeScaling := by
  intro L u hu
  refine ⟨scalePeriodPair L hu, rfl, rfl, mem_scaled_lattice_iff L hu, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [PeriodPair.weierstrassP, tsum_scaled_lattice L hu (fun l => 1 / (z - l) ^ 2 - 1 / l ^ 2),
      PeriodPair.weierstrassP, ← tsum_mul_left]
    congr 1; ext l
    have : z - u * l = u * (u⁻¹ * z - l) := by field_simp
    rw [this]; simp only [one_div, mul_pow, mul_inv, inv_pow]; ring
  · intro z
    rw [PeriodPair.derivWeierstrassP, tsum_scaled_lattice L hu (fun l => 2 / (z - l) ^ 3),
      PeriodPair.derivWeierstrassP, mul_neg, ← tsum_mul_left]
    congr 2; ext l
    have : z - u * l = u * (u⁻¹ * z - l) := by field_simp
    rw [this]; simp only [div_eq_mul_inv, mul_pow, mul_inv, inv_pow]; ring
  · rw [PeriodPair.g₂, PeriodPair.g₂, PeriodPair.G, PeriodPair.G,
      tsum_scaled_lattice L hu (fun l => (l ^ 4)⁻¹), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext l
    simp only [mul_pow, mul_inv, inv_pow]; ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, PeriodPair.G, PeriodPair.G,
      tsum_scaled_lattice L hu (fun l => (l ^ 6)⁻¹), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext l
    simp only [mul_pow, mul_inv, inv_pow]; ring

end ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion
