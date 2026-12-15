/- Reading edition
Proves quasi-periodicity of translated theta-type functions under lattice shifts and
congruent matrices, and shows Galois transport relations for product functions split into
transport relations for each factor.
-/

import P.Siegel.T.TransportOfEndomorphismsAndSimilitudes
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ thetaTwo2 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ}

theorem ActionCompatibilityData.shift_by_lattice_eq_smul (D : ActionCompatibilityData Ω χ J Θ) (x : ι → ℂ) (m : ι → ℤ) :
    L Ω (x + matrixCentralizer m) Θ = (ex (-logDeriv2 Ω x (matrixCentralizer m) / 2) * χ m) • L Ω x Θ := by
  have := translate_comp D.form x (matrixCentralizer m) Θ
  rw [D.law, map_smul] at this
  rw [mul_smul, this, smul_smul, ← ex_add, neg_div, neg_add_cancel, ex_zero, one_smul]
theorem ActionCompatibilityData.shift_invariant_by_twice_level (D : ActionCompatibilityData Ω χ J Θ) {N : ℕ} {x v : ι → ℂ} (hx : (N : ℂ) • x ∈ integerLattice4 ι) (hWitness : v ∈ integerLattice4 ι) :
    L Ω (x + (2 * N : ℂ) • v) Θ = L Ω x Θ := by
  obtain ⟨n, hn⟩ := form_lattice_eq_int Ω hx hWitness
  obtain ⟨m, hm⟩ := nsmul_mem_lattice N hWitness
  rw [mul_smul, two_smul, ← hm, ← map_add, D.shift_by_lattice_eq_smul, D.char_double_eq_one, map_add, form_add_right, hm, form_smul_right, ← form_smul_left, hn,
    ex_add_int2 (b := 0) (-n) (by push_cast; ring), ex_zero, one_mul, one_smul]
theorem ActionCompatibilityData.shift_eq_of_congruent_matrices (D : ActionCompatibilityData Ω χ J Θ) {N N' : ℕ} {X Y : Matrix ι ι ℤ} (h : sameValueAt N' X Y) (hd : 2 * N ^ 2 ∣ N')
    {x : ι → ℂ} (hx : (N : ℂ) • x ∈ integerLattice4 ι) : L Ω (hMem8 X *ᵥ x) Θ = L Ω (hMem8 Y *ᵥ x) Θ := by
  obtain ⟨v, hWitness, e⟩ := h.mulVec_shift_two_mul_level hd hx
  rw [e, D.shift_invariant_by_twice_level (smul_mulVec_mem_lattice Y hx) hWitness]
theorem two_sq_dvd {N N' : ℕ} (h : N ∣ N') : 2 * N ^ 2 ∣ 2 * N' ^ 2 := Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h 2)
theorem smul_add_mem_lattice {c : ℂ} {x y : ι → ℂ} (hx : c • x ∈ integerLattice4 ι) (hy : c • y ∈ integerLattice4 ι) : c • (x + y) ∈ integerLattice4 ι := by
  rw [smul_add]; exact add_mem hx hy
def Val (σ : ℂ ≃+* ℂ) (Θ thetaTwo2 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ integerLattice4 ι → σ (Θ y) = κ * thetaTwo2 (hMem8 (u N') *ᵥ y)
def GaloisTransportAt (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ thetaTwo2 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (N : ℕ) (y y' : ι → ℂ) (c : ℂ) : Prop :=
  ∀ x, (N : ℂ) • x ∈ integerLattice4 ι → σ (L Ω x Θ y) = c * L Ω (hMem8 (u (2 * N ^ 2)) *ᵥ x) thetaTwo2 y'
variable {N : ℕ} {y y' : ι → ℂ} {c κ : ℂ}
theorem Val.pm (h : Val σ Θ thetaTwo2 u κ) (hN : 0 < N) : GaloisTransportAt Ω σ Θ thetaTwo2 u N 0 0 κ := fun x hx => by
  simpa [translate_apply, sympForm_intCast, ex_zero] using h.2 N _ (by positivity) dvd_rfl x hx
theorem GaloisTransportAt.at (p : GaloisTransportAt Ω σ Θ thetaTwo2 u N y y' c) (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) (D' : ActionCompatibilityData Ω χ' J' thetaTwo2) (hN : 0 < N) {M M' : ℕ}
    (hd : M ∣ N) (h0 : 0 < M') (hd' : 2 * M ^ 2 ∣ M') {x : ι → ℂ} (hx : (M : ℂ) • x ∈ integerLattice4 ι) :
    σ (L Ω x Θ y) = c * L Ω (hMem8 (u M') *ᵥ x) thetaTwo2 y' := by
  rw [p x (smul_mem_lattice_of_dvd2 hd hx), ← D'.shift_eq_of_congruent_matrices (h.action_entry_compatible _ _ (by positivity) (two_sq_dvd hd)) dvd_rfl hx,
    D'.shift_eq_of_congruent_matrices (h.action_entry_compatible _ _ h0 hd') dvd_rfl hx]
theorem GaloisTransportAt.of_dvd2 (p : GaloisTransportAt Ω σ Θ thetaTwo2 u N y y' c) (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) (D' : ActionCompatibilityData Ω χ' J' thetaTwo2) (hN : 0 < N) {M : ℕ}
    (hd : M ∣ N) : GaloisTransportAt Ω σ Θ thetaTwo2 u M y y' c := fun _ hx =>
  p.at h D' hN hd (by have := Nat.pos_of_dvd_of_pos hd hN; positivity) dvd_rfl hx
theorem GaloisTransportAt.galois_apply_translate (p : GaloisTransportAt Ω σ Θ thetaTwo2 u N y y' c) (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) (F : CoordDual Ω) (hN : 0 < N) {t x : ι → ℂ}
    (ht : (N : ℂ) • t ∈ integerLattice4 ι) (hx : (N : ℂ) • x ∈ integerLattice4 ι) : σ (L Ω t (L Ω x Θ) y) =
      c * L Ω (hMem8 (u (2 * N ^ 2)) *ᵥ t) (L Ω (hMem8 (u (2 * N ^ 2)) *ᵥ x) thetaTwo2) y' := by
  have e : ∀ a b, logDeriv2 Ω a b = -logDeriv2 Ω b a := fun a b => eq_neg_of_add_eq_zero_left (F.mul_eq_smul_one_of_reverse a b)
  rw [translate_comp F, translate_comp F, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, p _ (smul_add_mem_lattice ht hx), e t, e (_ *ᵥ t),
    h.galois_exp_pairing (by positivity) dvd_rfl hx ht, mulVec_add, mul_left_comm]
theorem GaloisTransportAt.translateWitt (p : GaloisTransportAt Ω σ Θ thetaTwo2 u N y y' c) (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) (F : CoordDual Ω) (hN : 0 < N) {t : ι → ℂ}
    (ht : (N : ℂ) • t ∈ integerLattice4 ι) : GaloisTransportAt Ω σ Θ thetaTwo2 u N (y + t) (y' + hMem8 (u (2 * N ^ 2)) *ᵥ t)
      (c * ex (-logDeriv2 Ω (hMem8 (u (2 * N ^ 2)) *ᵥ t) y' / 2) / σ (ex (-logDeriv2 Ω t y / 2))) := fun x hx => by
  have := p.galois_apply_translate h F hN ht hx
  rw [translate_apply, translate_apply _ (_ *ᵥ t), map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((map_ne_zero σ).2 (ex_ne_zero _)), mul_comm, this, mul_assoc]
theorem GaloisTransportAt.shift (p : GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) y y' c) (D' : ActionCompatibilityData Ω χ' J' thetaTwo2) {v : ι → ℂ} (hWitness : v ∈ integerLattice4 ι) :
    GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) y (y' + (2 * N : ℂ) • v) (c * ex (-(N * logDeriv2 Ω v y'))) := fun x hx => by
  obtain ⟨n, hn⟩ := form_lattice_eq_int Ω hWitness (smul_mulVec_mem_lattice (u (2 * (2 * N) ^ 2)) hx)
  rw [p x hx]
  generalize hMem8 _ *ᵥ x = z at hn
  rw [translate_apply, translate_apply, add_right_comm, mul_smul, D'.theta_add_two_smul_lattice (nsmul_mem_lattice N hWitness), mul_assoc c, ← mul_assoc (ex _) (ex _),
    ← mul_assoc (_ * _) (ex _), ← ex_add, ← ex_add]
  congr 2
  refine ex_add_int2 (-n) ?_
  simp only [form_add_right, form_smul_left, form_smul_right] at hn ⊢
  push_cast at hn ⊢
  linear_combination -hn + N * D'.form.mul_eq_smul_one_of_reverse z v

def TransportCompatible2 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ thetaTwo2 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f', IsSeparatelyHolomorphic f' ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ∣ N → 0 < N → (∀ y y' c, GaloisTransportAt Ω σ Θ thetaTwo2 u N y y' c → GaloisTransportAt Ω σ f f' u N y y' c) ∧
    ∀ y, (N : ℂ) • y ∈ integerLattice4 ι → ∀ v ∈ integerLattice4 ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem GaloisThetaTransport.span_transport (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) (D : ActionCompatibilityData Ω χ' J' thetaTwo2) {f : (ι → ℂ) → ℂ}
    (hf : f ∈ Submodule.span ℂ {f | ∃ x, IsTorsionPoint x ∧ f = L Ω x Θ}) : TransportCompatible2 Ω σ Θ thetaTwo2 u f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, ⟨d, hd, hx⟩, rfl⟩ := hf
    have hx' := smul_mulVec_mem_lattice (u (2 * d ^ 2)) hx
    refine ⟨_, (translate_mem_thetaSpace D.form D.holomorphic (hMem8 (u (2 * d ^ 2)) *ᵥ x)).1, d, hd, fun N h1 hN =>
      ⟨fun y y' c p t ht => ?_, fun y hy v hWitness => ?_⟩⟩
    · rw [p.galois_apply_translate h D.form hN ht (smul_mem_lattice_of_dvd2 h1 hx), D.shift_eq_of_congruent_matrices (h.action_entry_compatible _ _ (by positivity) (two_sq_dvd h1)) dvd_rfl hx]
    · obtain ⟨n, hn⟩ := form_lattice_eq_int Ω (smul_mem_lattice_of_dvd2 h1 hx') hWitness
      rw [translate_apply, translate_apply, add_right_comm, D.remaining_condition (smul_add_mem_lattice hy (smul_mem_lattice_of_dvd2 h1 hx')) hWitness]
      congr 1
      refine (ex_add_int2 n ?_).symm
      simp only [form_add_right, form_smul_left, form_smul_right] at hn ⊢
      linear_combination hn
  | zero => exact ⟨0, isEntire_const 0, 1, one_pos, fun N _ _ => ⟨fun _ _ _ _ _ _ => by simp, by simp⟩⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', hf'.add hg', N₀ * N₁, by positivity, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N ((Dvd.intro _ rfl).trans a) b
    obtain ⟨p', q'⟩ := h' N ((Dvd.intro_left _ rfl).trans a) b
    exact ⟨fun y y' c r x hx => by simp only [Pi.add_apply, map_add, p y y' c r x hx, p' y y' c r x hx, mul_add],
      fun y hy v hWitness => by simp only [Pi.add_apply, q y hy v hWitness, q' y hy v hWitness]⟩
  | smul a f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ a • f', (isEntire_const _).mul hf', N₀, h0, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N a b
    exact ⟨fun y y' c r x hx => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, p y y' c r x hx, mul_left_comm],
      fun y hy v hWitness => by simp only [Pi.smul_apply, q y hy v hWitness]⟩

theorem transport_compose {χ₁ χ₂ chiThird chiFourth : (ι → ℤ) → ℂ} {J₁ J₂ J₁' jSecondPrime : Matrix ι ι ℝ} {xFirst thetaAlt phiThird profile : (ι → ℂ) → ℂ}
    {u₁ secondSeq : ℕ → Matrix ι ι ℤ} (D₁ : ActionCompatibilityData Ω χ₁ J₁ xFirst) (D₂ : ActionCompatibilityData Ω χ₂ J₂ thetaAlt) (D₁' : ActionCompatibilityData Ω chiThird J₁' phiThird)
    (D₂' : ActionCompatibilityData Ω chiFourth jSecondPrime profile) (h₁ : GaloisThetaTransport Ω σ xFirst phiThird u₁) (h₂ : GaloisThetaTransport Ω σ thetaAlt profile secondSeq) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ xFirst phiThird u₁ κ₁) (v₂ : Val σ thetaAlt profile secondSeq κ₂) {A B : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (hIndexJ : realSquareMatrix A * J₁ = J₂ * realSquareMatrix A) (hB : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → sameValueAt N (secondSeq N * A) (B * u₁ N)) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) y y' c, 0 < N →
      GaloisTransportAt Ω σ xFirst phiThird u₁ (N * N₀) y y' c →
      GaloisTransportAt Ω σ thetaAlt profile secondSeq N ((D : ℂ)⁻¹ • hMem8 A *ᵥ y) ((D : ℂ)⁻¹ • hMem8 B *ᵥ y') (c * κ₂ / κ₁) := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := scaled_similitude_preserves_form hD hA
  have hβ := scaled_similitude_preserves_form hD hB
  simp only [← smul_mulVec]
  set a := (D : ℂ)⁻¹ • hMem8 A with hadamardBlockMatrix
  set β := (D : ℂ)⁻¹ • hMem8 B with hBeta2
  obtain ⟨hFirstBound, hSecondBound⟩ := inverse_of_form_preserving hF ha
  have hNegConj : -(hMem8 Ω * aᵀ * hMem8 Ω) = (D : ℂ)⁻¹ • hMem8 (-(Ω * Aᵀ * Ω)) := by simp [hadamardBlockMatrix, intToComplex_transpose]
  rw [hNegConj] at hFirstBound hSecondBound
  generalize -(Ω * Aᵀ * Ω) = A' at hFirstBound hSecondBound
  set a' := (D : ℂ)⁻¹ • hMem8 A' with hAScale
  have ha' : a'ᵀ * hMem8 Ω * a' = hMem8 Ω := by
    calc a'ᵀ * hMem8 Ω * a' = (a * a')ᵀ * hMem8 Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [hSecondBound]; simp
  have hIntertwineA : a * local_rules J₁ = local_rules J₂ * a := by
    rw [hadamardBlockMatrix, smul_mul_assoc, mul_smul_comm, ← ofReal_realMatrix, ← map_mul, ← map_mul, hIndexJ]
  have hIntertwineAPrime : a' * local_rules J₂ = local_rules J₁ * a' := by
    rw [← mul_one (a' * _), ← hSecondBound, ← mul_assoc, mul_assoc a', ← hIntertwineA, ← mul_assoc, hFirstBound, one_mul]
  have hp := D₂.proj (comp_mem_thetaSpace ha' hIntertwineAPrime D₁.holomorphic) (fun h => D₁.ne (funext fun y => by
      simpa [hFirstBound] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ matrixCentralizer (((2 * D : ℕ) : ℤ) • m) = matrixCentralizer (A' *ᵥ m + A' *ᵥ m) := by
      rw [intVecToComplex_zsmul, hAScale, mulVec_smul, smul_mulVec, smul_smul, intToComplex_mulVec_cast, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [translate_comp_linear ha', this, D₁.law, D₁.char_double_eq_one, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := h₁.span_transport D₁' (f := fun y => thetaAlt (a *ᵥ y)) (by
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ ℂ fun y => a *ᵥ y) hp
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨a' *ᵥ x, by rw [hAScale, smul_mulVec]; exact (hx.mul _).isBetweenAt_of_affine hD, funext fun y => ?_⟩
    rw [LinearMap.funLeft_apply, translate_comp_linear ha', mulVec_mulVec, hFirstBound, one_mulVec])
  obtain ⟨w, -, hw⟩ := h₁.inv2 D₁'
  have hGEq : G = (κ₂ / κ₁) • fun y => profile (β *ᵥ y) := by
    refine funext (IsSeparatelyHolomorphic.eq_of_eq_on_torsion hG ((isEntire_const _).mul (by simpa using D₂'.holomorphic.1.comp β.mulVecLin 0)) fun t ht => ?_)
    obtain ⟨N, hN, ht⟩ := ht.isBetweenAt_of_affine hD
    replace ht := smul_mem_lattice_of_dvd2 (Dvd.intro N₀ rfl) ht
    have hN' : 0 < N * N₀ := by positivity
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    have ht' : ((N * N₀ : ℕ) : ℂ) • t ∈ integerLattice4 ι := by
      have := nsmul_mem_lattice D ht; rwa [smul_comm, smul_inv_smul₀ h0] at this
    obtain ⟨r1, r2⟩ := hrel _ (Dvd.intro_left _ rfl) hN'
    have e1 := r1 _ _ _ (v₁.pm hN') _ (smul_mulVec_mem_lattice (w (2 * (N * N₀) ^ 2)) ht')
    obtain ⟨v, hWitness, e⟩ := (congr_iff_limMatrix_eq.2 (by simpa using (hw _ c).2) : sameValueAt _ (u₁ _ * w _) 1).mulVec_shift_two_mul_level dvd_rfl ht'
    obtain ⟨v', hv', e'⟩ := (congr_iff_limMatrix_eq.2 (by
      rw [map_mul, congr_iff_limMatrix_eq.1 (link _ c), map_mul, mul_assoc, (hw _ c).2, mul_one]) :
        sameValueAt (2 * (N * N₀) ^ 2) (secondSeq (2 * (N * N₀) ^ 2) * A * w (2 * (N * N₀) ^ 2)) B).mulVec_shift_two_mul_level dvd_rfl ht
    have e2 := v₂.2 _ _ c dvd_rfl _ (smul_mulVec_mem_lattice A (smul_mulVec_mem_lattice (w (2 * (N * N₀) ^ 2)) ht))
    rw [mulVec_mulVec _ (hMem8 (secondSeq _)), mulVec_mulVec _ (_ * _), ← map_mul, ← map_mul, e', D₂'.remaining_condition (smul_mulVec_mem_lattice _ ht) hv',
      mulVec_smul, mulVec_smul, mulVec_smul, ← smul_mulVec, ← smul_mulVec] at e2
    simp only [translate_apply, sympForm_intCast, neg_zero, zero_div, ex_zero, one_mul, zero_add] at e1
    rw [mulVec_mulVec _ (hMem8 (u₁ _)), ← map_mul, e, map_one, one_mulVec, r2 _ ht' v hWitness, e2] at e1
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v₁.1, e1, mul_comm]
  refine ⟨D * D * N₀, by positivity, fun N y y' c hN p x hx => ?_⟩
  have hN' : 0 < N * (D * D * N₀) := by positivity
  have hz : ((N * (D * D * N₀) : ℕ) : ℂ) • (D : ℂ)⁻¹ • a' *ᵥ x ∈ integerLattice4 ι := by
    have := nsmul_mem_lattice N₀ (smul_mulVec_mem_lattice A' hx)
    rw [hAScale, smul_mulVec]; simp only [smul_smul] at this ⊢
    convert this using 2; push_cast; field_simp
  have hz' : ((N * (D * D * N₀) : ℕ) : ℂ) • a' *ᵥ x ∈ integerLattice4 ι := by
    have := nsmul_mem_lattice D hz; rwa [smul_comm, smul_inv_smul₀ h0] at this
  have e1 := (hrel _ ((Dvd.intro_left _ rfl).mul_left _) hN').1 _ _ _ p _ hz'
  have e2 := D₂'.shift_eq_of_congruent_matrices (link _ (by positivity)) dvd_rfl hz
  rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_smul (hMem8 A), mulVec_smul (hMem8 (u₁ _)),
    mulVec_smul (hMem8 B), ← smul_mulVec, ← smul_mulVec, mulVec_mulVec x a, hSecondBound, one_mulVec] at e2
  rw [translate_comp_linear ha, mulVec_mulVec, hSecondBound, one_mulVec, hGEq, map_smul, Pi.smul_apply, translate_comp_linear hβ, ← e2,
    ← D₂'.shift_eq_of_congruent_matrices (h₂.action_entry_compatible _ _ (by positivity) (two_sq_dvd (Dvd.intro _ rfl))) dvd_rfl hx] at e1
  rw [e1, smul_eq_mul]; ring

theorem shift_product_function (f f' : (ι → ℂ) → ℂ) (x y : ι ⊕ ι → ℂ) :
    L (fromBlocks Ω 0 0 Ω) x (fun y => f (y ∘ .inl) * f' (y ∘ .inr)) y =
      L Ω (x ∘ .inl) f (y ∘ .inl) * L Ω (x ∘ .inr) f' (y ∘ .inr) := by
  rw [translate_apply, translate_apply, translate_apply, pairing_fromBlocks, neg_add, add_div, ex_add, mul_mul_mul_comm]; rfl
theorem castMatrix_fromBlocks (a b c d : Matrix ι ι ℤ) : hMem8 (fromBlocks a b c d) = fromBlocks (hMem8 a) (hMem8 b) (hMem8 c) (hMem8 d) := by
  ext (i | i) (j | j) <;> rfl
theorem productTransport_iff {p p' q q' : ι → ℂ} : GaloisTransportAt (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => thetaTwo2 (y ∘ .inl) * thetaTwo2 (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c ↔
    ∀ x z, (N : ℂ) • x ∈ integerLattice4 ι → (N : ℂ) • z ∈ integerLattice4 ι → σ (L Ω x Θ p) * σ (L Ω z Θ q) =
      c * (L Ω (hMem8 (u (2 * N ^ 2)) *ᵥ x) thetaTwo2 p' * L Ω (hMem8 (u (2 * N ^ 2)) *ᵥ z) thetaTwo2 q') := by
  simp only [GaloisTransportAt, shift_product_function, castMatrix_fromBlocks, map_zero, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, map_mul,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨fun h x z ⟨m, hm⟩ ⟨n, hn⟩ => h (Sum.elim x z) ⟨Sum.elim m n, ?_⟩, fun h x ⟨m, hm⟩ =>
    h _ _ ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩ ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
theorem GaloisTransportAt.abelianProd {q q' : ι → ℂ} {d : ℂ} (h : GaloisTransportAt Ω σ Θ thetaTwo2 u N y y' c) (h' : GaloisTransportAt Ω σ Θ thetaTwo2 u N q q' d) :
    GaloisTransportAt (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) (fun y => thetaTwo2 (y ∘ .inl) * thetaTwo2 (y ∘ .inr))
      (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim y q) (Sum.elim y' q') (c * d) :=
  productTransport_iff.2 fun x z hx hz => by rw [h x hx, h' z hz]; ring
theorem split_product_transport {p p' q q' : ι → ℂ} (h : GaloisTransportAt (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => thetaTwo2 (y ∘ .inl) * thetaTwo2 (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ integerLattice4 ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ integerLattice4 ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, GaloisTransportAt Ω σ Θ thetaTwo2 u N p p' a ∧ GaloisTransportAt Ω σ Θ thetaTwo2 u N q q' b ∧ a * b = c := by
  obtain ⟨x₀, hx, h1⟩ := h1
  obtain ⟨z₀, hz, h2⟩ := h2
  rw [← map_ne_zero σ] at h1 h2
  replace h := productTransport_iff.1 h
  refine ⟨c * L Ω (hMem8 (u (2 * N ^ 2)) *ᵥ z₀) thetaTwo2 q' / σ (L Ω z₀ Θ q), c * L Ω (hMem8 (u (2 * N ^ 2)) *ᵥ x₀) thetaTwo2 p' / σ (L Ω x₀ Θ p),
    fun x a => ?_, fun z a => ?_, ?_⟩ <;> field_simp
  · linear_combination h x z₀ a hz
  · linear_combination h x₀ z hx a
  · linear_combination -c * h x₀ z₀ hx hz
theorem GaloisTransportAt.const {c' : ℂ} (h : GaloisTransportAt Ω σ Θ thetaTwo2 u N y y' c) (h' : GaloisTransportAt Ω σ Θ thetaTwo2 u N y y' c')
    (h1 : ∃ x, (N : ℂ) • x ∈ integerLattice4 ι ∧ L Ω x Θ y ≠ 0) : c ≠ 0 ∧ c = c' := by
  obtain ⟨x, hx, h1⟩ := h1
  rw [← map_ne_zero σ, h x hx] at h1
  exact ⟨left_ne_zero_of_mul h1, mul_right_cancel₀ (right_ne_zero_of_mul h1) ((h x hx).symm.trans (h' x hx))⟩

end Siegel2.GaloisActionOnDomainPoints
