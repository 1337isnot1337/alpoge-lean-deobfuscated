/- Reading edition
Constructs parameters using powers of two and proves that positive input constants admit a
common exponent supporting the required parameter choices.
-/

module
public import P.Auxiliary.A.AuxiliaryParameterChoiceConstraintsPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Log2

private theorem exists_large_mul_le_two_pow (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @exists_pow_le_two_pow Val.empty2 c 1
  refine ⟨b₀ + 10000, by omega, ?_⟩
  have h := hb (b₀ + 10000) (by omega)
  rw [pow_one] at h
  exact le_trans (Nat.le_add_right _ 2) h

private def linearGrowthFactor (a : ℕ) : ℕ := 464 + 2 * (12 * (a * 466) + 11)
private def quadraticGrowthFactor (a : ℕ) : ℕ := a * linearGrowthFactor a + 1021 * (a * linearGrowthFactor a + linearGrowthFactor a) + 1

private def buildParameters (k : ConstParams) (g : AuxiliaryParameters) (I₁ I₂ l l₂ T₂ T' : ℕ) : ParameterSet :=
  let T := T' + (l + 1)
  { T', l, T₂, l₂, I₁, I₂
    H := 2 ^ (10 * g.ζ) - 1, b := 10 * g.ζ, π := 2 ^ g.p, q := 2 ^ (22 * g.ζ)
    baseScale2 := 2 ^ g.R, firstRadius := 2 ^ g.R, layoutScale := 2 ^ g.R, k₀ := 2 ^ (g.A₁ + g.Γ + g.p + g.ζ), W₀ := 2 ^ g.w₀
    y := 2 ^ (g.Γ + g.Ω), Co := 2 ^ (2 * g.A₁ + 2 * g.ζ), coefficientScale := 2 ^ (4 * g.A₁ + 3 * g.ζ)
    no := 2 ^ (12 * g.A₁ + 10 * g.ζ), γ₁ := 2 ^ g.Γ, zetaEq := g.ζ, σ₁ := 2 ^ g.s₁, q₁ := g.μ
    RoutingDataIndex := 2 ^ (3 * g.A₂ + 2 * I₂ + 3 * g.ζ), thirdScaleBound := 2 ^ (6 * g.A₂ + 4 * I₂ + 5 * g.ζ)
    secondaryScale := 2 ^ (18 * g.A₂ + 12 * I₂ + 16 * g.ζ), γ₂ := 2 ^ I₂
    alphaBound := 4 * (0 + k.K * 2 ^ (12 * g.A₁ + 10 * g.ζ)) + g.ζ
    σ₂ := 2 ^ g.s₂, σ₃ := 2 ^ (2 * g.A₁ + g.Γ + 2 * (l + 1) + I₂ + g.ζ)
    D₁ := 2 ^ (25 * (g.A₂ + I₂)), D := 2 ^ (2 * l₂), d := 2 * l₂, D_pos := Nat.two_pow_pos _
    s := 2 ^ (g.Ω + T + 11 * g.ζ), Δ := 2 ^ (g.Ω + T), h₀ := 2 ^ (g.Ω + 22 * g.ζ)
    h := 2 ^ (g.Ω + 22 * g.ζ) * 2 ^ T + 1
    firstScale := 2 ^ (g.Ω + T + g.A₁ + g.Γ + g.ζ), secondScaleBound := 2 ^ (g.Ω + T + g.A₂ + I₂ + 2 * g.ζ)
    localScale := 2 ^ (2 * g.A₁ + 2 * (l + 1) + I₂ + 2 * g.ζ), firstScaleBound := 2 ^ (2 * g.A₁ + 2 * (l + 1) + 2 * I₂ + g.A₂ + 2 * g.ζ)
    Λ := T₂ + l₂ + g.A₁ + (l + 1) + g.A₂ + I₂ + 2 * g.ζ
    sizeFactor := 2 ^ g.remWidth, x₂ := 2 ^ (g.w₀ + 5 * g.τ + g.ζ), levelStepCount := 2 ^ g.τ, W₃ := 2 ^ g.w₃
    v₀ := 2 ^ g.Ω, v := 2 ^ (g.Ω + 5 * g.ζ), lam := 2 ^ g.ζ, z := 2 ^ g.ζ, kt := 2 ^ (74 * g.ζ)
    C₀ := 2 ^ (23 * g.ζ), C₀' := 2 ^ (24 * g.ζ), n := 2 ^ (73 * g.ζ), primeScale := 2 ^ (g.p + 1032 * g.τ)
    c₁ := 2 ^ (g.Ω + T + 23 * g.ζ), c := 2 ^ (g.Ω + T + g.Γ + 13 * g.ζ), c₂ := 2 ^ (g.Ω + T + g.Γ + 14 * g.ζ)
    g := 2 ^ (g.Ω + T + 11 * g.ζ), m₁ := 2 ^ (g.Ω + T + g.Γ + 2 * g.ζ), m₃ := 2 ^ (g.Ω + T + 9 * g.ζ)
    branchSize := 2 ^ (74 * g.ζ), w := 3 * T, finalScale := 2 ^ (g.Ω + 167 * g.ζ) }

private theorem buildParameters_spec (k : ConstParams) {g : AuxiliaryParameters} (hμ : Upper g.μ g.ν) (I₁ I₂ l l₂ T₂ T' : ℕ) :
    PowerOfTwoConstraints (buildParameters k g I₁ I₂ l l₂ T₂ T') g := by
  constructor
  all_goals first | exact hμ | exact Nat.sub_add_cancel Nat.one_le_two_pow | rfl

theorem exists_exponent_for_parameter_choice (k : ConstParams) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ choiceData : AuxConstants, choiceData.e' = e' →
    ∃ P g, Choice k choiceData P g := by
  refine ⟨2 * quadraticGrowthFactor k.a + 8, by omega, fun choiceData he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + choiceData.x + choiceData.C + choiceData.C₂ + choiceData.C₃ + choiceData.n₀ + choiceData.β +
    choiceData.K := ⟨_, rfl⟩
  obtain ⟨ν, hν, hc⟩ := exists_large_mul_le_two_pow ((10400 + 20 * choiceData.C₂ + 2 * choiceData.C₃) * quadraticGrowthFactor k.a * (10000 + choiceData.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + choiceData.C₃) * ν := ⟨_, rfl⟩
  have hNuLe4 : 10000 * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  have hC3NuLe : choiceData.C₃ * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 464 * ζ := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (Γ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, α₀ = 12 * A₁ + 11 * ζ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = Γ + 2 * α₀ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  have hTauEqQuMulZeta : τ = quadraticGrowthFactor k.a * ζ := by subst_vars; unfold quadraticGrowthFactor linearGrowthFactor; ring
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + choiceData.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, hMuDef⟩ : ∃ μ, μ = 10 * l + S + choiceData.C₃ * (2 * τ) := ⟨_, rfl⟩
  have hGammaAddLeAOne : Γ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have hITwoLeATwo : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have hμ : Upper μ ν := by
    have e : μ = (10400 + 20 * choiceData.C₂ + 2 * choiceData.C₃) * quadraticGrowthFactor k.a * (10000 + choiceData.C₃) * ν + S := by
      rw [hMuDef, hl, hTauEqQuMulZeta, hζ]; ring
    have hS' : S ≤ S * ν := Nat.le_mul_of_pos_right _ (by omega)
    unfold Upper
    rw [add_mul] at hc
    omega
  have hHundredMuLeTwoPow : 100 * μ ≤ 2 ^ (74 * ζ) :=
    le_of_bounds (Upper.mul (Upper.of_nat2 100) hμ) (Lower.two_pow _) (by show 100 + ν ≤ 74 * ζ; omega)
  have hHundredTwoPowLeTwoPowTau : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ :=
    le_of_bounds (Upper.mul (Upper.of_nat2 100) (Upper.two_pow _)) (Lower.two_pow _) (by show 100 + 74 * ζ ≤ τ; omega)
  obtain ⟨remWidth, hwb⟩ : ∃ remWidth, remWidth = 10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = remWidth + A₂ + I₂ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = w₀ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = w₀ + (A₁ + (463 * ζ + 2 * α₀) + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨Ω, hOmegaDef⟩ : ∃ Ω, Ω = p + (l + 1) := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = Γ + p + (Ω + Γ + ζ + (l + 1)) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = remWidth + 2 * A₁ + I₂ + 2 * (l + 1) + (Ω + Γ + A₁ + ζ + (l + 1)) + Γ := ⟨_, rfl⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ = Ω + 4 * ζ - τ - 2 * 2 ^ τ := ⟨_, rfl⟩
  have hOmegaEqTenMulPow : Ω = 10 * 2 ^ τ := by
    clear * - hwb hw₀ hp hOmegaDef hHundredMuLeTwoPow hHundredTwoPowLeTwoPowTau hMuDef hl hτ hl₂ hI₂ hα₀ hS
    omega
  have hSumEq7 : w₃ + τ + 2 * 2 ^ τ = Ω + 4 * ζ := by
    clear * - hw₃ hOmegaEqTenMulPow hHundredMuLeTwoPow hHundredTwoPowLeTwoPowTau hMuDef hl
    omega
  have hcon : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + choiceData.x + choiceData.C + choiceData.C₂ + choiceData.C₃ + choiceData.n₀ + choiceData.β + choiceData.K +
      choiceData.C₃ * (2 * τ) ≤ μ := by
    clear * - hMuDef hS
    omega
  have hTwoTauLeMulZeta : 2 * τ ≤ choiceData.e' * ζ := by
    rw [he, hTauEqQuMulZeta]; ring_nf; omega
  let g : AuxiliaryParameters := ⟨ν, ζ, μ, τ, Γ, Ω, A₁, A₂, α₀, p, R, w₀, remWidth, w₃, s₁, s₂⟩
  refine ⟨buildParameters k g (Γ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) (Ω + Γ + A₁ + ζ), g, ?_, ?_,
    buildParameters_spec k hμ _ _ _ _ _ _, rfl, h3⟩
  · exact ⟨hA₁, hA₂, hΓ, rfl, hα₀, hI₂, hl₂, hτ, hl, rfl, rfl, hw₀, hp, hR, hOmegaDef, rfl, hs₁, hs₂, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · have hTenLLeMu : 10 * l ≤ μ := by omega
    exact ⟨⟨hν, hNuLe4, hGammaAddLeAOne, hITwoLeATwo, hTenLLeMu, hOmegaEqTenMulPow⟩, ⟨hHundredMuLeTwoPow, hHundredTwoPowLeTwoPowTau⟩, hcon, hC3NuLe, hTwoTauLeMulZeta, hSumEq7⟩

end AuxiliaryTheory.SignedSumProduct
