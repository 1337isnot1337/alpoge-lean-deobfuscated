/- Reading edition
Develops calculus for complex matrix sequences that are eventually divisible by every
level or have bounded denominators, closed under sums, products and transposes, then
applies it to intertwine affine block matrices.
-/

import P.Siegel.E.ExtendedThetaAndAffineSymplecticBlocks
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def IsAsymptoticallyDivisible {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K, 0 < K → K₀ ∣ K → ∃ Z, X K = (N : ℂ) • intToComplex3 Z
def HasBoundedDenominator4 {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop := ∃ D : ℕ, 0 < D ∧ ∀ K, ∃ Z, (D : ℂ) • X K = intToComplex3 Z
section
variable {a b c : Type} {X X' : ℕ → Matrix a b ℂ} {Y : ℕ → Matrix b c ℂ}
theorem castMatrix_add (A B : Matrix a b ℤ) : intToComplex3 (A + B) = intToComplex3 A + intToComplex3 B := by ext; simp [intToComplex3]
theorem castMatrix_sub (A B : Matrix a b ℤ) : intToComplex3 (A - B) = intToComplex3 A - intToComplex3 B := by ext; simp [intToComplex3]
theorem castMatrix_neg2 (A : Matrix a b ℤ) : intToComplex3 (-A) = -intToComplex3 A := by ext; simp [intToComplex3]
theorem castMatrix_zsmul2 (n : ℤ) (A : Matrix a b ℤ) : intToComplex3 (n • A) = (n : ℂ) • intToComplex3 A := by ext; simp [intToComplex3, -zsmul_eq_mul]
theorem intToComplex_mul [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : intToComplex3 (A * B) = intToComplex3 A * intToComplex3 B := by ext; simp [intToComplex3, mul_apply]
theorem castMatrix_transpose (A : Matrix a b ℤ) : intToComplex3 Aᵀ = (intToComplex3 A)ᵀ := rfl
theorem IsAsymptoticallyDivisible.congr (h : IsAsymptoticallyDivisible X) (e : ∀ K, 0 < K → X' K = X K) : IsAsymptoticallyDivisible X' := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN; ⟨K₀, h0, fun K p q => e K p ▸ h K p q⟩
theorem IsAsymptoticallyDivisible.add (h : IsAsymptoticallyDivisible X) (h' : IsAsymptoticallyDivisible X') : IsAsymptoticallyDivisible fun K => X K + X' K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h N hN
  obtain ⟨K₁, h1, h'⟩ := h' N hN
  refine ⟨K₀ * K₁, by positivity, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p ((Dvd.intro _ rfl).trans q)
  obtain ⟨Z', e'⟩ := h' K p ((Dvd.intro_left _ rfl).trans q)
  exact ⟨Z + Z', by rw [castMatrix_add, smul_add, ← e, ← e']⟩
theorem IsAsymptoticallyDivisible.neg2 (h : IsAsymptoticallyDivisible X) : IsAsymptoticallyDivisible fun K => -X K := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨-Z, by rw [castMatrix_neg2, smul_neg, ← e]⟩⟩
theorem IsAsymptoticallyDivisible.sub2 (h : IsAsymptoticallyDivisible X) (h' : IsAsymptoticallyDivisible X') : IsAsymptoticallyDivisible fun K => X K - X' K := (h.add h'.neg2).congr fun _ _ => sub_eq_add_neg _ _
theorem IsAsymptoticallyDivisible.scaleChain {a' b' : Type} (h : IsAsymptoticallyDivisible X) (f : a' → b' → a) (f' : a' → b' → b) :
    IsAsymptoticallyDivisible fun K => Matrix.of fun i j => X K (f i j) (f' i j) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by simp only [e]; rfl⟩⟩
theorem IsAsymptoticallyDivisible.T (h : IsAsymptoticallyDivisible X) : IsAsymptoticallyDivisible fun K => (X K)ᵀ := h.scaleChain (fun _ j => j) fun i _ => i
theorem IsAsymptoticallyDivisible.isBetweenAt_of_affine (h : IsAsymptoticallyDivisible X) {D : ℕ} (hD : 0 < D) : IsAsymptoticallyDivisible fun K => (D : ℂ)⁻¹ • X K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h (D * N) (by positivity)
  refine ⟨K₀, h0, fun K p q => (h K p q).imp fun Z e => ?_⟩
  beta_reduce
  rw [e, Nat.cast_mul, mul_smul, inv_smul_smul₀ (by exact_mod_cast hD.ne')]
theorem IsAsymptoticallyDivisible.mul [Fintype b] (h : IsAsymptoticallyDivisible X) (h' : HasBoundedDenominator4 Y) : IsAsymptoticallyDivisible fun K => X K * Y K := fun N hN => by
  obtain ⟨D, hD, h'⟩ := h'
  obtain ⟨K₀, h0, h⟩ := h (N * D) (by positivity)
  refine ⟨K₀, h0, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p q
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [e, intToComplex_mul, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, mul_smul]⟩
theorem HasBoundedDenominator4.scaleChain {a' b' : Type} (h : HasBoundedDenominator4 X) (f : a' → b' → a) (f' : a' → b' → b) :
    HasBoundedDenominator4 fun K => Matrix.of fun i j => X K (f i j) (f' i j) :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by
    ext i j; exact congrFun (congrFun e _) _⟩⟩
theorem HasBoundedDenominator4.T (h : HasBoundedDenominator4 X) : HasBoundedDenominator4 fun K => (X K)ᵀ := h.scaleChain (fun _ j => j) fun i _ => i
theorem HasBoundedDenominator4.mul_of_divisible [Fintype b] (h : HasBoundedDenominator4 X) (h' : IsAsymptoticallyDivisible Y) : IsAsymptoticallyDivisible fun K => X K * Y K :=
  (h'.T.mul h.T).T.congr fun K _ => by simp
theorem boundedDenom_of_intMatrix (Z : ℕ → Matrix a b ℤ) : HasBoundedDenominator4 fun K => intToComplex3 (Z K) := ⟨1, one_pos, fun K => ⟨Z K, by simp⟩⟩
theorem HasBoundedDenominator4.add (h : HasBoundedDenominator4 X) (h' : HasBoundedDenominator4 X') : HasBoundedDenominator4 fun K => X K + X' K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨(D' : ℤ) • Z + (D : ℤ) • Z', by rw [castMatrix_add, castMatrix_zsmul2, castMatrix_zsmul2, ← e, ← e']; push_cast; module⟩
theorem HasBoundedDenominator4.smul_int (h : HasBoundedDenominator4 X) (k : ℕ → ℤ) : HasBoundedDenominator4 fun K => (k K : ℂ) • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨k K • Z, by rw [castMatrix_zsmul2, ← e, smul_comm]⟩⟩
theorem HasBoundedDenominator4.neg2 (h : HasBoundedDenominator4 X) : HasBoundedDenominator4 fun K => -X K := by simpa using h.smul_int fun _ => -1
theorem HasBoundedDenominator4.sub2 (h : HasBoundedDenominator4 X) (h' : HasBoundedDenominator4 X') : HasBoundedDenominator4 fun K => X K - X' K := by simpa only [sub_eq_add_neg] using h.add h'.neg2
theorem HasBoundedDenominator4.isBetweenAt_of_affine (h : HasBoundedDenominator4 X) {E : ℕ} (hE : 0 < E) : HasBoundedDenominator4 fun K => (E : ℂ)⁻¹ • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D * E, by positivity, fun K => (h K).imp fun Z e => by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (by exact_mod_cast hE.ne'), e]⟩
theorem HasBoundedDenominator4.mul [Fintype b] (h : HasBoundedDenominator4 X) (h' : HasBoundedDenominator4 Y) : HasBoundedDenominator4 fun K => X K * Y K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [intToComplex_mul, ← e, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, smul_smul, mul_comm]⟩
theorem boundedDenom_const_of_divisible_sub {A : Matrix a b ℂ} (h : IsAsymptoticallyDivisible fun K => A - X K) (h' : HasBoundedDenominator4 X) : HasBoundedDenominator4 fun _ => A := by
  obtain ⟨K, h0, h⟩ := h 1 one_pos
  obtain ⟨Z, e⟩ := h K h0 dvd_rfl
  obtain ⟨D, hD, h⟩ := h'.add (boundedDenom_of_intMatrix fun _ => Z)
  refine ⟨D, hD, fun _ => (h K).imp fun Z' e' => ?_⟩
  rw [← e', show A = X K + intToComplex3 Z by simpa [sub_eq_iff_eq_add'] using e]
theorem sub_of_congruent {A B : ℕ → Matrix a b ℤ} (h : ∀ K, 0 < K → MatrixModEq K (A K) (B K)) : IsAsymptoticallyDivisible fun K => intToComplex3 (A K) - intToComplex3 (B K) :=
  fun N hN => ⟨N, hN, fun K p q => by
    choose Z hDataZ using fun i j => (Int.natCast_dvd_natCast.2 q).trans (h K p i j)
    exact ⟨Matrix.of Z, by beta_reduce; rw [← castMatrix_sub]; ext i j; simp [intToComplex3, hDataZ, -Matrix.sub_apply]⟩⟩
theorem matrixModEq_of_cast_sub_eq_smul {A B Z : Matrix a b ℤ} {N : ℕ} (h : intToComplex3 A - intToComplex3 B = (N : ℂ) • intToComplex3 Z) : MatrixModEq N A B := fun i j =>
  ⟨Z i j, Int.cast_injective (α := ℂ) (by simpa [intToComplex3] using congrFun (congrFun h i) j)⟩
theorem IsAsymptoticallyDivisible.eq_zero_of_const {A : Matrix a b ℂ} (h : IsAsymptoticallyDivisible fun _ => A) : A = 0 := by
  obtain ⟨K, h0, h1⟩ := h 1 one_pos
  obtain ⟨Z, rfl⟩ := h1 K h0 dvd_rfl
  ext i j
  have : Z i j = 0 := eq_zero_of_forall_dvd fun N hN => by
    obtain ⟨K, h0, h1⟩ := h N hN
    obtain ⟨Z', e⟩ := h1 K h0 dvd_rfl
    exact ⟨Z' i j, Int.cast_injective (α := ℂ) (by simpa [intToComplex3] using congrFun (congrFun e i) j)⟩
  simp [intToComplex3, this]
end

def TransportUniqueness (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ thetaTwo2 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop :=
  ∀ (N : ℕ) (y p q : ι → ℂ) (a b : ℂ), 0 < N → IsRealValued y → IsRealValued p → IsRealValued q → GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) y p a →
    GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) y q b → ∃ v ∈ integerLattice4 ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * logDeriv2 Ω v p))
omit [DecidableEq ρ] in
theorem quadForm_transpose_mul_eq_pairing (p q : Matrix ι ρ ℂ) (m : ρ → ℂ) : m ⬝ᵥ (pᵀ * hMem8 Ω * q) *ᵥ m = logDeriv2 Ω (p *ᵥ m) (q *ᵥ m) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, logDeriv2]
theorem transport_difference_asymptotic {χ₁ χ₂ chiThird chiFourth : (ι → ℤ) → ℂ} {J₁ J₂ J₁' jSecondPrime : Matrix ι ι ℝ} {xFirst thetaAlt phiThird profile : (ι → ℂ) → ℂ}
    {u₁ secondSeq : ℕ → Matrix ι ι ℤ} (D₁ : ActionCompatibilityData Ω χ₁ J₁ xFirst) (D₂ : ActionCompatibilityData Ω χ₂ J₂ thetaAlt) (D₁' : ActionCompatibilityData Ω chiThird J₁' phiThird)
    (D₂' : ActionCompatibilityData Ω chiFourth jSecondPrime profile) (h₁ : GaloisThetaTransport Ω σ xFirst phiThird u₁) (h₂ : GaloisThetaTransport Ω σ thetaAlt profile secondSeq) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ xFirst phiThird u₁ κ₁) (v₂ : Val σ thetaAlt profile secondSeq κ₂) (hCompat52 : TransportUniqueness Ω σ thetaAlt profile secondSeq) {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (hIndexJ : realSquareMatrix A * J₁ = J₂ * realSquareMatrix A) (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → sameValueAt N (secondSeq N * A) (A' * u₁ N)) {v v' w w' b : Matrix ι ρ ℂ} {s s' t t' c : Matrix ρ ρ ℂ}
    {γ β : Matrix ι ι ℂ} (hγ : γ = (D : ℂ)⁻¹ • hMem8 A) (hβ : β = (D : ℂ)⁻¹ • hMem8 A') (hRegion3 : IsRealMatrix v') (hBox : IsRealMatrix w) (hRegionW : IsRealMatrix w')
    (hb : HasBoundedDenominator4 fun _ => b) (hc : HasBoundedDenominator4 fun _ => c) (hw : w = γ * v + b)
    (ht : ∀ m, m ⬝ᵥ t *ᵥ m = m ⬝ᵥ (s + c - bᵀ * hMem8 Ω * (γ * v)) *ᵥ m) {k : ℕ → ℤ}
    (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) {B B' : ℕ → Matrix ι ρ ℤ} {C C' : ℕ → Matrix ρ ρ ℤ}
    (l₁ : AffineTransportCondition Ω σ xFirst phiThird u₁ κ₁ v v' s s' B C) (l₂ : AffineTransportCondition Ω σ thetaAlt profile secondSeq κ₂ w w' t t' B' C') {Δ : ℕ → Matrix ρ ρ ℂ}
    (hΔ : ∀ K, Δ K = t' - s' + (w' - β * v')ᵀ * hMem8 Ω * (β * (v' - intToComplex3 (B K))) + intToComplex3 (C K) +
      (intToComplex3 (B' K))ᵀ * hMem8 Ω * (hMem8 (secondSeq K) * b) - (k K : ℂ) • c - intToComplex3 (C' K)) :
    (IsAsymptoticallyDivisible fun K => w' - β * v' - (intToComplex3 (B' K) + hMem8 (secondSeq K) * b - β * intToComplex3 (B K))) ∧ IsAsymptoticallyDivisible fun K => Δ K + (Δ K)ᵀ := by
  obtain ⟨N₀, h0, H⟩ := transport_compose D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ hD hA hIndexJ hB link
  obtain ⟨d, hd, hb⟩ := hb
  obtain ⟨d', hd', hc⟩ := hc
  obtain ⟨b₀, hb⟩ := hb 0
  obtain ⟨c₀, hc⟩ := hc 0
  have F := D₁.form
  have sβ := scaled_similitude_preserves_form hD hB
  rw [← hβ] at sβ
  have rβ : IsRealMatrix β := fun i j => by simp [hβ, intToComplex_apply]
  have main : ∀ N K : ℕ, 0 < N → 0 < K → 2 * (2 * (N * (d * d')) * N₀) ^ 2 ∣ K → ∀ m, (N : ℂ) • m ∈ integerLattice4 ρ →
      (∃ l ∈ integerLattice4 ι, (w' - β * v' - (intToComplex3 (B' K) + hMem8 (secondSeq K) * b - β * intToComplex3 (B K))) *ᵥ m = (N : ℂ) • l) ∧
        ex (m ⬝ᵥ Δ K *ᵥ m / 2) = 1 := fun N K hN hK hKProp m hm => by
    have z : ∀ {a : Type} (x : Matrix a ρ ℂ) (x₀) (e e' : ℕ), (e : ℂ) • x = intToComplex3 x₀ →
        ((N * (e * e') : ℕ) : ℂ) • x *ᵥ m ∈ integerLattice4 a := fun x x₀ e e' h => by
      have := nsmul_mem_lattice e' (smul_mulVec_mem_lattice2 x₀ hm)
      rw [← h, smul_mulVec, smul_smul, smul_smul] at this
      convert this using 2; push_cast; ring
    have hZb := z b b₀ d d' hb
    have zc := z c c₀ d' d hc
    rw [mul_comm d'] at zc
    have hM : 0 < N * (d * d') := by positivity
    have hNDvd : N ∣ N * (d * d') := Dvd.intro _ rfl
    generalize N * (d * d') = M at *
    replace hm := smul_mem_lattice_of_dvd2 hNDvd hm
    have d2 : 2 * (2 * M) ^ 2 ∣ K := (two_sq_dvd (Dvd.intro _ rfl)).trans hKProp
    have d1 : M ∣ 2 * M := Dvd.intro_left _ rfl
    have hM2 := IsTorsionPoint.taggedConsistencyRows ⟨M, hM, hm⟩
    have p1 := (H (2 * M) _ _ _ (by omega) (l₁ _ K hK hKProp m (smul_mem_lattice_of_dvd2 (d1.mul_right _) hm))).translateWitt h₂ F (by omega)
      (smul_mem_lattice_of_dvd2 d1 hZb)
    obtain ⟨ν, hν, hNu⟩ := (h₂.action_entry_compatible _ _ hK d2).mulVec_shift_two_mul_level (two_sq_dvd d1) hZb
    have hBound := smul_mulVec_mem_lattice (secondSeq (2 * (2 * M) ^ 2)) hZb
    rw [← smul_mulVec, ← smul_mulVec, ← hγ, ← hβ, mulVec_mulVec m γ, ← add_mulVec, ← hw] at p1
    obtain ⟨l, hl, e1, e2⟩ := hCompat52 M _ _ _ _ _ hM (hBox.mul_vec_eq_of_cm_fixed_torsion hM2) ((rβ.mul_vec_eq_of_cm_fixed_torsion ((hRegion3.sub2 (isReal_castMatrix _)).mul_vec_eq_of_cm_fixed_torsion hM2)).add (IsTorsionPoint.taggedConsistencyRows ⟨M, hM, hBound⟩))
      ((hRegionW.sub2 (isReal_castMatrix _)).mul_vec_eq_of_cm_fixed_torsion hM2) p1 (l₂ _ K hK d2 m (smul_mem_lattice_of_dvd2 d1 hm))
    have hBm := smul_mulVec_mem_lattice2 (B' K) hm
    obtain ⟨n₁, h1⟩ := form_lattice_eq_int Ω hl hBm
    obtain ⟨n₂, h2⟩ := form_lattice_eq_int Ω hl hBound
    obtain ⟨n₃, h3⟩ := form_lattice_eq_int Ω hν hBm
    have s1 : σ (ex (m ⬝ᵥ t *ᵥ m / 2)) = σ (ex (m ⬝ᵥ s *ᵥ m / 2)) * ex (k K * (m ⬝ᵥ c *ᵥ m) / 2) *
        σ (ex (-logDeriv2 Ω (b *ᵥ m) ((γ * v) *ᵥ m) / 2)) := by
      rw [← galois_exp_dotProduct hK ((two_sq_dvd d1).trans d2) (hk K hK) hm zc, ← map_mul, ← map_mul, ← ex_add, ← ex_add, ht, sub_mulVec,
        add_mulVec, dotProduct_sub, dotProduct_add, quadForm_transpose_mul_eq_pairing]
      congr 2; ring
    have alg : ∀ {E E' G H I a a' : ℂ}, a ≠ 0 → a' ≠ 0 →
        κ₂ * ex E / (a * ex I * a') = κ₁ * ex E' / a * κ₂ / κ₁ * ex G / a' * ex H → ex E = ex (E' + G + H + I) :=
      fun {E E' G H I a a'} p q h => by
        have := ex_ne_zero I
        have := v₁.1
        have := v₂.1
        simp only [ex_add]; field_simp at h; linear_combination h
    rw [s1] at e2
    obtain ⟨n, hn⟩ := ex_eq_exp_value (alg ((map_ne_zero σ).2 (ex_ne_zero _)) ((map_ne_zero σ).2 (ex_ne_zero _)) e2)
    have hBlockEq : logDeriv2 Ω (intToComplex3 (B K) *ᵥ m) (v' *ᵥ m) = logDeriv2 Ω (β *ᵥ intToComplex3 (B K) *ᵥ m) (β *ᵥ v' *ᵥ m) := by rw [form_mulVec_mulVec, sβ, logDeriv2]
    rw [hBlockEq] at hn
    simp only [hΔ, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, quadForm_transpose_mul_eq_pairing] at hn e1 ⊢
    simp only [← mulVec_mulVec, sub_mulVec, mulVec_sub] at hn e1 ⊢
    rw [sub_eq_iff_eq_add.1 e1] at hn ⊢
    rw [hNu] at hn h2 ⊢
    generalize β *ᵥ v' *ᵥ m = V at *
    generalize β *ᵥ intToComplex3 (B K) *ᵥ m = X at *
    generalize intToComplex3 (B' K) *ᵥ m = Y at *
    generalize hMem8 (secondSeq K) *ᵥ b *ᵥ m = Z at *
    obtain ⟨e, rfl⟩ := hNDvd
    refine ⟨⟨_, nsmul_mem_lattice (2 * e) (add_mem hl hν), by push_cast; module⟩, (ex_add_int2 (n + n₁ - n₂ + n₃) ?_).trans ex_zero⟩
    have c1 := F.mul_eq_smul_one_of_reverse Y l
    have c2 := F.mul_eq_smul_one_of_reverse Y ν
    have hSelfY := F.self Y
    have hSelfX := F.self X
    simp only [logDeriv2, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hn h1 h2 h3 c1 c2 hSelfY hSelfX ⊢
    push_cast at hn h1 h2 h3 ⊢
    linear_combination hn + h1 - h2 + h3 - N * e * c1 - N * e * c2 - hSelfY / 2 + hSelfX / 2
  refine ⟨fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩,
    fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩⟩
  · choose l hl e using fun j => (main N K hN hK hd _ (nsmul_mem_lattice N (cast_mem_lattice (Pi.single j 1)))).1
    choose z hz using hl
    refine ⟨(Matrix.of z)ᵀ, ?_⟩
    ext i j
    have := congrFun (e j) i
    rw [← hz] at this
    simpa [mulVec, dotProduct, intVecToComplex_apply, Pi.single_apply, intToComplex3] using this
  · choose z hz using symm_entries_divisible_of_exp_trivial hN fun m hm => (main N K hN hK hd m hm).2
    exact ⟨(2 : ℤ) • Matrix.of z, by ext i j; simp [intToComplex3, hz, -zsmul_eq_mul]; ring⟩

def ValuationFieldModels (Ω : Matrix ι ι ℤ) (γ : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ) : BlockMatrix ι ρ ℂ :=
  hInitialBound3 γ b (-(bᵀ * hMem8 Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * hMem8 Ω * b))
omit [DecidableEq ι] in
theorem blockMatrix_mul {R : Type} [CommRing R] (a a' : Matrix ι ι R) (b b' : Matrix ι ρ R) (q q' : Matrix ρ ι R) (k k' : R)
    (c c' : Matrix ρ ρ R) : hInitialBound3 a b q k c * hInitialBound3 a' b' q' k' c' =
      hInitialBound3 (a * a') (a * b' + b) (q * a' + k • q') (k * k') (q * b' + k • c' + c) := by
  ext (i | i | i) (j | j | j) <;> simp [hInitialBound3, mul_apply, one_apply, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem blockMatrix_sub_divisible {a a' : ℕ → Matrix ι ι ℂ} {b b' : ℕ → Matrix ι ρ ℂ} {q q' : ℕ → Matrix ρ ι ℂ} {k : ℕ → ℂ}
    {c c' : ℕ → Matrix ρ ρ ℂ} (h1 : IsAsymptoticallyDivisible fun K => a K - a' K) (h2 : IsAsymptoticallyDivisible fun K => b K - b' K) (h3 : IsAsymptoticallyDivisible fun K => q K - q' K)
    (h4 : IsAsymptoticallyDivisible fun K => c K - c' K) :
    IsAsymptoticallyDivisible fun K => hInitialBound3 (a K) (b K) (q K) (k K) (c K) - hInitialBound3 (a' K) (b' K) (q' K) (k K) (c' K) := fun N hN => by
  obtain ⟨K₁, p1, h1⟩ := h1 N hN
  obtain ⟨K₂, p2, h2⟩ := h2 N hN
  obtain ⟨K₃, hStep16, h3⟩ := h3 N hN
  obtain ⟨constBound2, hConstPos6, h4⟩ := h4 N hN
  refine ⟨K₁ * K₂ * (K₃ * constBound2), by positivity, fun K p d => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K p (((Dvd.intro _ rfl).mul_right _).trans d)
  obtain ⟨Z₂, e2⟩ := h2 K p (((Dvd.intro_left _ rfl).mul_right _).trans d)
  obtain ⟨Z₃, e3⟩ := h3 K p (((Dvd.intro _ rfl).mul_left _).trans d)
  obtain ⟨hFirst12, hSecond15⟩ := h4 K p (((Dvd.intro_left _ rfl).mul_left _).trans d)
  refine ⟨fromBlocks Z₁ (fromCols 0 Z₂) (fromRows Z₃ 0) (fromBlocks 0 hFirst12 0 0), ?_⟩
  ext (i | i | i) (j | j | j) <;> first
    | exact congrFun (congrFun e1 i) j | exact congrFun (congrFun e2 i) j | exact congrFun (congrFun e3 i) j
    | exact congrFun (congrFun hSecond15 i) j | simp [hInitialBound3, intToComplex3]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem blockMatrix_boundedDenom {a : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {q : ℕ → Matrix ρ ι ℂ} {c : ℕ → Matrix ρ ρ ℂ}
    (h1 : HasBoundedDenominator4 a) (h2 : HasBoundedDenominator4 b) (h3 : HasBoundedDenominator4 q) (h4 : HasBoundedDenominator4 c) : HasBoundedDenominator4 fun K => hInitialBound3 (a K) (b K) (q K) 1 (c K) := by
  obtain ⟨K₁, p1, h1⟩ := h1
  obtain ⟨K₂, p2, h2⟩ := h2
  obtain ⟨K₃, hStep16, h3⟩ := h3
  obtain ⟨constBound2, hConstPos6, h4⟩ := h4
  refine ⟨K₁ * K₂ * K₃ * constBound2, by positivity, fun K => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K
  obtain ⟨Z₂, e2⟩ := h2 K
  obtain ⟨Z₃, e3⟩ := h3 K
  obtain ⟨hFirst12, hSecond15⟩ := h4 K
  simp only [← Matrix.ext_iff, intToComplex3, map_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 e3 hSecond15
  refine ⟨fromBlocks ((K₂ * K₃ * constBound2 : ℤ) • Z₁) (fromCols 0 ((K₁ * K₃ * constBound2 : ℤ) • Z₂)) (fromRows ((K₁ * K₂ * constBound2 : ℤ) • Z₃) 0)
    (fromBlocks (diagonal fun _ => K₁ * K₂ * K₃ * constBound2) ((K₁ * K₂ * K₃ : ℤ) • hFirst12) 0 (diagonal fun _ => K₁ * K₂ * K₃ * constBound2)), ?_⟩
  ext (i | i | i) (j | j | j) <;> simp [hInitialBound3, intToComplex3, -zsmul_eq_mul, ← e1, ← e2, ← e3, ← hSecond15, one_apply, diagonal_apply] <;> ring
theorem boundedDenom_intMatrixCast (Z : ℕ → Matrix ι ι ℤ) : HasBoundedDenominator4 fun K => hMem8 (Z K) := boundedDenom_of_intMatrix Z
theorem affineBlock_boundedDenom {γ : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {c : ℕ → Matrix ρ ρ ℂ} (h1 : HasBoundedDenominator4 γ) (h2 : HasBoundedDenominator4 b) (h3 : HasBoundedDenominator4 c) :
    HasBoundedDenominator4 fun K => ValuationFieldModels Ω (γ K) (b K) (c K) :=
  blockMatrix_boundedDenom h1 h2 ((h2.T.mul (boundedDenom_intMatrixCast fun _ => Ω)).mul h1).neg2
    (h3.sub2 (by simpa using ((h2.T.mul (boundedDenom_intMatrixCast fun _ => Ω)).mul h2).isBetweenAt_of_affine two_pos))
theorem AffineThetaData.scaleChain {Θ thetaTwo2 : (ι → ℂ) → ℂ} {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → BlockMatrix ι ρ ℤ}
    (M : AffineThetaData Ω σ Θ thetaTwo2 v v' s s' U) (F : CoordDual Ω) {k : ℕ → ℤ} (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) :
    (IsAsymptoticallyDivisible fun K => hMem8 (U K) - hInitialBound3 (hMem8 (U K).toBlocks₁₁) (intToComplex3 (topRightBlock (U K)))
      (-((intToComplex3 (topRightBlock (U K)))ᵀ * hMem8 Ω * hMem8 (U K).toBlocks₁₁)) (k K) (intToComplex3 (bottomRightBlock (U K)))) ∧
    (IsAsymptoticallyDivisible fun K => (hMem8 (U K).toBlocks₁₁)ᵀ * hMem8 Ω * hMem8 (U K).toBlocks₁₁ - (k K : ℂ) • hMem8 Ω) ∧
    IsAsymptoticallyDivisible fun K => intToComplex3 (bottomRightBlock (U K)) - (intToComplex3 (bottomRightBlock (U K)))ᵀ + (intToComplex3 (topRightBlock (U K)))ᵀ * hMem8 Ω * intToComplex3 (topRightBlock (U K)) := by
  choose! l a b c d using fun K (hK : 0 < K) => M.block_form_decomposition F hK
  have e := fun K hK => intCast_eq_of_exp_div_eq hK ((a K hK).symm.trans (hk K hK))
  refine ⟨(sub_of_congruent (B := fun K => integralSymplecticBlock Ω _ _ (k K) _) fun K hK => congr_iff_limMatrix_eq.2 ((congr_iff_limMatrix_eq.1 (b K hK)).trans ?_)).congr
    fun K _ => by rw [← castMatrix_intBlock]; rfl, (sub_of_congruent (B := fun K => k K • Ω) fun K hK =>
      congr_iff_limMatrix_eq.2 ((congr_iff_limMatrix_eq.1 (c K hK)).trans ?_)).congr fun K _ => by rw [intToComplex_mul, intToComplex_mul, castMatrix_zsmul2]; rfl,
    (sub_of_congruent d).congr fun K _ => by rw [castMatrix_sub, castMatrix_neg2, intToComplex_mul, intToComplex_mul, sub_neg_eq_add]; rfl⟩
  · simp only [integralSymplecticBlock, zmodCast_eq, blockMatrix_map, eq_intCast, e K hK]
  · rw [reduceMod_smul, reduceMod_smul, e K hK]
theorem intertwine_affine_blocks {χ₁ χ₂ chiThird chiFourth : (ι → ℤ) → ℂ} {J₁ J₂ J₁' jSecondPrime : Matrix ι ι ℝ} {xFirst thetaAlt phiThird profile : (ι → ℂ) → ℂ}
    (D₁ : ActionCompatibilityData Ω χ₁ J₁ xFirst) (D₂ : ActionCompatibilityData Ω χ₂ J₂ thetaAlt) (D₁' : ActionCompatibilityData Ω chiThird J₁' phiThird) (D₂' : ActionCompatibilityData Ω chiFourth jSecondPrime profile)
    (F₂ : ProjectiveThetaEmbedding Ω thetaAlt) (F₂' : ProjectiveThetaEmbedding Ω profile) {v v' w w' b b' : Matrix ι ρ ℂ} {s s' t t' c c' : Matrix ρ ρ ℂ}
    {U₁ U₂ : ℕ → BlockMatrix ι ρ ℤ} (M₁ : AffineThetaData Ω σ xFirst phiThird v v' s s' U₁) (M₂ : AffineThetaData Ω σ thetaAlt profile w w' t t' U₂)
    {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (hIndexJ : realSquareMatrix A * J₁ = J₂ * realSquareMatrix A)
    (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → sameValueAt N ((U₂ N).toBlocks₁₁ * A) (A' * (U₁ N).toBlocks₁₁)) {γ β : Matrix ι ι ℂ}
    (hγ : γ = (D : ℂ)⁻¹ • hMem8 A) (hβ : β = (D : ℂ)⁻¹ • hMem8 A') (hRegion3 : IsRealMatrix v') (hBox : IsRealMatrix w) (hRegionW : IsRealMatrix w')
    (hb : HasBoundedDenominator4 fun _ => b) (hc : HasBoundedDenominator4 fun _ => c) (sc : c.IsSymm) (sc' : c'.IsSymm) (hw : w = γ * v + b)
    (ht : t = s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * hMem8 Ω * b - bᵀ * hMem8 Ω * (γ * v)))) (hw' : w' = β * v' + b')
    (ht' : t' = s' + (c' + (2 : ℂ)⁻¹ • ((β * v')ᵀ * hMem8 Ω * b' - b'ᵀ * hMem8 Ω * (β * v')))) :
    (HasBoundedDenominator4 fun _ => b') ∧ (HasBoundedDenominator4 fun _ => c') ∧ IsAsymptoticallyDivisible fun K => hMem8 (U₂ K) * ValuationFieldModels Ω γ b c - ValuationFieldModels Ω β b' c' * hMem8 (U₁ K) := by
  have F := D₁.form
  obtain ⟨κ₁, V₁⟩ := M₁.am.val
  obtain ⟨κ₂, V₂⟩ := M₂.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M₁.integralMatrixAction D₁' V₁
  obtain ⟨v₂, h₂, l₂⟩ := M₂.integralMatrixAction D₂' V₂
  choose! k hk using fun K (hK : 0 < K) => exists_galois_root_power σ hK
  have S : GaloisThetaSystem3 Ω σ thetaAlt profile _ κ₂ := ⟨⟨_, _, D₂⟩, ⟨_, _, D₂'⟩, h₂, v₂, F₂, F₂'⟩
  obtain ⟨e₃, he3⟩ := transport_difference_asymptotic D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ (fun N _ _ _ _ _ hN => S.exists_lattice_shift_of_bounded_entries hN) hD hA hIndexJ hB link hγ hβ hRegion3 hBox hRegionW
    hb hc hw (fun m => by
      simp only [ht, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, quadForm_transpose_mul_eq_pairing,
        smul_eq_mul]
      linear_combination (1 / 2) * F.mul_eq_smul_one_of_reverse (b *ᵥ m) ((γ * v) *ᵥ m)) hk l₁ l₂ fun _ => rfl
  obtain ⟨n₁, -, f₁⟩ := M₁.scaleChain F hk
  obtain ⟨n₂, e₄, f₂⟩ := M₂.scaleChain F hk
  have e₁ : IsAsymptoticallyDivisible fun K => hMem8 (U₂ K).toBlocks₁₁ * γ - β * hMem8 (U₁ K).toBlocks₁₁ :=
    ((sub_of_congruent link).isBetweenAt_of_affine hD).congr fun K _ => by rw [hγ, hβ, intToComplex_mul, intToComplex_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  have hLinGamma : HasBoundedDenominator4 fun _ : ℕ => γ := hγ ▸ (boundedDenom_intMatrixCast fun _ => A).isBetweenAt_of_affine hD
  have hLinBeta : HasBoundedDenominator4 fun _ : ℕ => β := hβ ▸ (boundedDenom_intMatrixCast fun _ => A').isBetweenAt_of_affine hD
  have sβ : ∀ {a : Type} (Z : Matrix ι a ℂ), βᵀ * (hMem8 Ω * (β * Z)) = hMem8 Ω * Z := fun Z => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hβ, scaled_similitude_preserves_form hD hB]
  have hO : (hMem8 Ω)ᵀ = -hMem8 Ω := by rw [← intToComplex_transpose, F.fiberPerm, map_neg]
  have hLinOmega := boundedDenom_intMatrixCast fun _ => Ω
  have bu := boundedDenom_intMatrixCast fun K => (U₁ K).toBlocks₁₁
  have hLinU2 := boundedDenom_intMatrixCast fun K => (U₂ K).toBlocks₁₁
  have hBoundedU1 := boundedDenom_of_intMatrix fun K => topRightBlock (U₁ K)
  have hBoundedU2 := boundedDenom_of_intMatrix fun K => topRightBlock (U₂ K)
  have hBoundU1 := boundedDenom_of_intMatrix fun K => bottomRightBlock (U₁ K)
  have hBoundU2 := boundedDenom_of_intMatrix fun K => bottomRightBlock (U₂ K)
  simp only [hw', ht', add_sub_cancel_left] at e₃ he3
  have hSum := hBoundedU2.add (hLinU2.mul hb)
  have hApprox := boundedDenom_const_of_divisible_sub e₃ (hSum.sub2 (hLinBeta.mul hBoundedU1))
  have hSumBlock := hApprox.add (hLinBeta.mul hBoundedU1)
  have hFamilyProp : IsAsymptoticallyDivisible fun K => (-((intToComplex3 (topRightBlock (U₂ K)))ᵀ * hMem8 Ω * hMem8 (U₂ K).toBlocks₁₁) * b +
      (k K : ℂ) • (c - (2 : ℂ)⁻¹ • (bᵀ * hMem8 Ω * b)) + intToComplex3 (bottomRightBlock (U₂ K))) -
      (-(b'ᵀ * hMem8 Ω * β) * intToComplex3 (topRightBlock (U₁ K)) + (1 : ℂ) • intToComplex3 (bottomRightBlock (U₁ K)) + (c' - (2 : ℂ)⁻¹ • (b'ᵀ * hMem8 Ω * b'))) :=
    ((((((he3.sub2 ((e₃.T.mul hLinOmega).mul hSumBlock)).sub2 ((hSum.T.mul hLinOmega).mul_of_divisible e₃)).add f₁).sub2 f₂).sub2
      ((hb.T.mul_of_divisible e₄).mul hb)).isBetweenAt_of_affine two_pos).neg2.congr fun K _ => by
      simp only [transpose_add, transpose_sub, transpose_mul, transpose_smul, transpose_transpose, hO, sc.eq, sc'.eq,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc, sβ, Nat.cast_ofNat]
      module
  have hLinHalf : ∀ {X : ℕ → Matrix ρ ρ ℂ}, HasBoundedDenominator4 X → HasBoundedDenominator4 fun K => (2 : ℂ)⁻¹ • X K := fun h => by simpa using h.isBetweenAt_of_affine two_pos
  have hLinConst : HasBoundedDenominator4 fun _ : ℕ => c' := boundedDenom_const_of_divisible_sub (hFamilyProp.neg2.congr fun K _ => by module)
    (((((((hBoundedU2.T.mul hLinOmega).mul hLinU2).neg2.mul hb).add ((hc.sub2 (hLinHalf ((hb.T.mul hLinOmega).mul hb))).smul_int k)).add hBoundU2).sub2
      ((((hApprox.T.mul hLinOmega).mul hLinBeta).neg2.mul hBoundedU1).add hBoundU1)).add (hLinHalf ((hApprox.T.mul hLinOmega).mul hApprox)))
  refine ⟨hApprox, hLinConst, (((n₂.mul (affineBlock_boundedDenom hLinGamma hb hc)).sub2 ((affineBlock_boundedDenom hLinBeta hApprox hLinConst).mul_of_divisible n₁)).add (blockMatrix_sub_divisible (k := fun K => k K) e₁
    (e₃.neg2.congr fun K _ => ?_) ((((((e₃.T.mul hLinOmega).mul hLinBeta).mul bu).sub2 ((hSum.T.mul hLinOmega).mul_of_divisible e₁)).add
      ((hb.T.mul_of_divisible e₄).mul hLinGamma)).congr fun K _ => ?_) hFamilyProp)).congr fun K _ => by
      rw [sub_mul, mul_sub, ValuationFieldModels, ValuationFieldModels, blockMatrix_mul, blockMatrix_mul, mul_one, one_mul, sub_sub_sub_comm, sub_add_cancel]⟩
  · module
  · simp only [transpose_add, transpose_sub, transpose_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, sβ]
    module

end Siegel2.GaloisActionOnDomainPoints
