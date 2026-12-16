/- Reading edition
Uses multiplicative closure and derivative estimates to control scaled powers of a
generated submodule with a second grading bound independent of the exponent.
-/

import P.AdditionalResults.L.LaurentMonomialsAndFilteredJacobians
import P.AdditionalResults.S.SubmodulePowerFiltrationBounds

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.BigradedPowerBounds.C
open IntermediateField DerivationHeights.Frame2.J Submodule UniformBounds2 UniformBounds2.AdaptedBasisBounds.Descent6
open Set (range)
variable {k F K S β σ κ ι : Type} [Field k] [Field F] [Field K] [Field S] [Algebra F K] [Algebra K S] [Algebra F S] [IsScalarTower F K S] {Ψ : ℕ → ℕ → Submodule F S}
  (one : 1 ∈ Ψ 0 0) (mul : ∀ c d c' d', Ψ c d * Ψ c' d' ≤ Ψ (c + c') (d + d'))
theorem cancel_factor_in_power_quotient {Ξ : S} (z : Ξ ≠ 0) (n : ℕ) (s₀ s₁ ρ l t X v P J H Θ : S) : (s₀ * (ρ * Ξ * (X * (l * t) * X * v))) ^ (n + 1) * P * J / (s₁ * (Ξ * H)) / Θ =
    s₀ ^ (n + 1) / s₁ * ((ρ * Ξ) ^ n * ρ * (H⁻¹ * (P * (J / Θ)) * (l * X ^ 2) ^ (n + 1) * v ^ (n + 1)) * t ^ (n + 1)) := by
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination s₀ ^ (n + 1) * s₁⁻¹ * ((ρ * Ξ) ^ n * ρ * (H⁻¹ * (P * (J * Θ⁻¹)) * (l * X ^ 2) ^ (n + 1) * v ^ (n + 1)) * t ^ (n + 1)) * mul_inv_cancel₀ z
include one mul
omit [Algebra F K] [IsScalarTower F K S] in
theorem scale2 {a : S} {c d : ℕ} (p : a ∈ Ψ c d) (n : ℕ) : a ^ n ∈ Ψ (n * c) (n * d) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [_root_.pow_succ, add_one_mul, add_one_mul]
    exact mul _ _ _ _ (mul_mem_mul ih p)
variable [Fintype σ] {ξ : σ → S} {x : ι → K}
theorem exists_uniform_bigraded_power_containment {q m lam W : ℕ} {X L : Fin q → K} {a : K} {G : Submodule F K} (o : 1 ∈ range x) (hx : ∀ i, algebraMap K S (x i) ∈ Ψ 0 1) (hLNe4 : ∀ i, L i ≠ 0)
    (st : ∀ i ρ c d e, (∀ v ∈ span F (range x) ^ (e + 2), ρ * algebraMap K S v ∈ Ψ c d ∧ ρ * (∏ i, ξ i) * algebraMap K S v ∈ Ψ c d) →
      ∀ v ∈ span F (range x) ^ e, ρ * algebraMap K S (L i * X i ^ 2 * v) ∈ Ψ (c + 1) d) (hg : ∀ i, ∀ f ∈ G, X i / L i ^ m * f ∈ span F (range x))
    (cast_val_of_dvd : ∀ c, ∃ e, span F (range x) ^ (c + e) ≤ span F (range (X ^ c)) * span F (range x) ^ e) (hMonomialMem4 : ∀ B ≤ W, algebraMap K S a * (∏ i, ξ i) ^ B ∈ Ψ (lam * W) 0) :
    ∃ d, ∀ J, ∀ g ∈ G ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d := by
  rcases W.eq_zero_or_pos with rfl | hWPos10
  · refine ⟨0, fun J g h => ?_⟩
    rw [zero_mul, _root_.pow_zero] at h
    obtain ⟨t, rfl⟩ := mem_one.1 h
    rw [mul_comm (a ^ _), map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, map_pow]
    simpa using smul_mem _ t (scale2 one mul (hMonomialMem4 0 le_rfl) (m * J))
  have o' : 1 ∈ span F (range x) := subset_span o
  have z : ∀ c, span F (range x) ^ c ≤ (Ψ 0 c).comap (IsScalarTower.toAlgHom F K S).toLinearMap := fun c => by
    induction c with
    | zero => rw [_root_.pow_zero]; exact one_le.2 (show algebraMap K S 1 ∈ Ψ 0 0 by rw [map_one]; exact one)
    | succ c ih =>
      rw [_root_.pow_succ]
      refine mul_le.2 fun u hu v hWitness => ?_
      have a2 : algebraMap K S v ∈ Ψ 0 1 := (span_le (p := (Ψ 0 1).comap (IsScalarTower.toAlgHom F K S).toLinearMap)).2 (Set.range_subset_iff.2 hx) hWitness
      change algebraMap K S (u * v) ∈ Ψ (0 + 0) (c + 1)
      rw [map_mul]
      exact mul 0 c 0 1 (mul_mem_mul (ih hu) a2)
  generalize span F (range x) = V at *
  generalize ∏ i, ξ i = Ξ at *
  have it : ∀ i d e n ρ c, (∀ B ≤ n, ∀ v ∈ V ^ (e + 2 * n), ρ * Ξ ^ B * algebraMap K S v ∈ Ψ c d) → ∀ v ∈ V ^ e, ρ * algebraMap K S ((L i * X i ^ 2) ^ n * v) ∈ Ψ (c + n) d := fun i d e n => by
    induction n with
    | zero => exact fun ρ c h v m => by simpa using h 0 le_rfl v m
    | succ n ih =>
      intro ρ c h v m
      have := ih (ρ * algebraMap K S (L i * X i ^ 2)) (c + 1) (fun B p u r => by
        rw [mul_right_comm ρ, mul_assoc, ← map_mul]
        exact st i _ c d _ (fun u r => ⟨h B (p.trans n.le_succ) u r, by rw [mul_assoc ρ, ← _root_.pow_succ]; exact h (B + 1) (Nat.succ_le_succ p) u r⟩) u r) v m
      rwa [mul_assoc, ← map_mul, ← mul_assoc, ← _root_.pow_succ', add_right_comm] at this
  have hStep : ∀ d i (ρ : K) c e, (∀ v ∈ (V ^ W) ^ (e + 2), algebraMap K S (ρ * v) ∈ Ψ c d) → ∀ v ∈ (V ^ W) ^ e,
      algebraMap K S (ρ * a * L i ^ W * (X i ^ W) ^ 2 * v) ∈ Ψ (c + (lam * W + W)) d := fun d i ρ c e h v hWitness => by
    rw [← pow_mul] at h hWitness
    have := it i d (W * e) W (algebraMap K S (ρ * a)) (c + lam * W) (fun B p u r => by
      have := mul _ _ _ _ (mul_mem_mul (h u (by rwa [mul_add, mul_comm W 2])) (hMonomialMem4 B p))
      rwa [map_mul, mul_right_comm, ← mul_assoc, ← map_mul] at this) v hWitness
    rwa [← map_mul, add_assoc, show ρ * a * ((L i * X i ^ 2) ^ W * v) = ρ * a * L i ^ W * (X i ^ W) ^ 2 * v by ring] at this
  have hPowSpan : ∀ T, ∃ N, (V ^ W) ^ (T + N) ≤ span F (range ((X ^ W) ^ T)) * (V ^ W) ^ N := fun T => (cast_val_of_dvd (W * T)).imp fun N p => by
    obtain ⟨N', hN⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left N hWPos10)
    rw [← pow_mul V, ← pow_mul V, ← pow_mul X, mul_add W, hN, ← add_assoc, pow_add V _ N', pow_add V N, ← mul_assoc]
    exact mul_le_mul' p le_rfl
  have hw : ∀ i, ∀ f ∈ G ^ W, X i ^ W / (L i ^ W) ^ m * f ∈ V ^ W := fun i f p => by
    have := SubmodulePowerFiltration.scale2 (hg i) W f p
    rwa [div_pow, pow_right_comm] at this
  obtain ⟨N, cast_val_of_dvd⟩ := hPowSpan (2 * (m * 1) + 1 + 0 * m)
  obtain ⟨d, h0⟩ : ∃ d, (V ^ W) ^ (2 * (m * 1) + 1 + 0 * m + N) ≤ (Ψ 0 d).comap (IsScalarTower.toAlgHom F K S).toLinearMap := ⟨_, (pow_mul V _ _).ge.trans (z _)⟩
  refine ⟨d, fun J g h => ?_⟩
  have := SubmodulePowerFiltration.pow_mul_mem_filtration_of_mem_pow (fun c => (Ψ c d).comap (IsScalarTower.toAlgHom F K S).toLinearMap) (V := V ^ W) (G := G ^ W) (X := X ^ W) (E := fun _ => a)
    (L := L ^ W) (a := a) (p := 2) (q := lam * W + W) (m := m) (W := 1) (r := 0) (N := N) (hStep d) (fun i => pow_ne_zero W (hLNe4 i)) hw
    (fun i => ⟨1, one_le.1 (_root_.pow_zero _).ge, by rw [_root_.pow_zero, pow_one]⟩) cast_val_of_dvd h0 J g (by rwa [one_mul, ← pow_mul]) 1
    (by simpa only [one_pow] using pow_mem_pow _ (pow_mem_pow V o' W) (2 * (m * 1) + 1 + 0 * m + N))
  rw [show (lam * W + W) * m * 1 * J = (lam + 1) * m * W * J by ring, mul_one] at this
  exact this
variable [Fintype β] [DecidableEq β] [DecidableEq σ] [Fintype κ] [DecidableEq κ] [Algebra k S] [CharZero k] [Algebra k F] [Algebra k K] [IsScalarTower k F K] [IsScalarTower k K S]
  {s : β → F} {y : κ → K} {D : κ → Derivation F K K} {Δ : β ⊕ σ ⊕ κ → Derivation k S S} (tb : IsTranscendenceBasis k s) (f : TranscendenceBasisWithDualDerivations y D)
  (g : TranscendenceBasisWithDualDerivations (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ) {Θ : K}
  (ext : ∀ (v : β ⊕ σ ⊕ κ → S) (P : MvPolynomial (β ⊕ σ ⊕ κ) k) g n r c c' d, map_log_jacobian_det Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, g ^ n ∈ Ψ (n * c) (n * d) →
    g ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ γ i) * (map_log_jacobian_det Δ v / ∏ i, v i) / algebraMap K S Θ ∈ Ψ c' (r * d) → g * (map_log_jacobian_det Δ v / ∏ i, v i) / algebraMap K S Θ ∈ Ψ (c + 1) d)
include tb f g ext
theorem log_jacobian_div_prod_mul_mem {V : Submodule F K} (hV : ∀ i, x i ∈ V) (o : 1 ∈ range x) (top : adjoin F (range x) = ⊤) {X l t : K} (hXNeZero5 : X ≠ 0) (hX : X ∈ V) (hl : X * l ∈ V) {w B : ℕ}
    (ht : algebraMap K S t ∈ Ψ w 0) (hε : X * (l * t) ∈ V) {h : κ → K} (hh : ∀ i, X * (l ^ B * h i) ∈ V ∧ X * (l ^ B / h i) ∈ V) (hJacNe4 : map_log_jacobian_det D h ≠ 0) (ρ : S) (c d e : ℕ)
    (hρ : ∀ v ∈ V ^ (e + 2), ρ * algebraMap K S v ∈ Ψ c d ∧ ρ * (∏ i, ξ i) * algebraMap K S v ∈ Ψ c d) (v : K) (hWitness : v ∈ V ^ e) :
    ρ * algebraMap K S (l * t * (map_log_jacobian_det D h / ∏ i, h i) / Θ * X ^ 2 * v) ∈ Ψ (c + 1) d := by
  have := charZero_of_algebra k F
  have hSmulMem : ∀ (t : F) {a c d}, a ∈ Ψ c d → algebraMap F S t * a ∈ Ψ c d := fun t a _ _ p => Algebra.smul_def t a ▸ smul_mem _ t p
  have hPowMem : ∀ n : ℕ, ∀ v ∈ V ^ ((n + 1) * (e + 2)), (ρ * ∏ i, ξ i) ^ n * ρ * algebraMap K S v ∈ Ψ ((n + 1) * c) ((n + 1) * d) := fun n => by
    induction n with
    | zero => simpa using fun v m => (hρ v m).1
    | succ n ih =>
      intro v m
      rw [add_one_mul, pow_add] at m
      rw [add_one_mul _ c, add_one_mul _ d]
      refine Submodule.mul_induction_on m (fun a p b q => ?_) fun a b p q => by rw [map_add, mul_add]; exact add_mem p q
      rw [_root_.pow_succ, mul_right_comm _ _ ρ, map_mul, mul_mul_mul_comm]
      exact mul _ _ _ _ (mul_mem_mul (ih a p) (hρ b q).2)
  have he : ∀ j : Fin 1, X * (fun _ => l) j ∈ V := fun _ => hl
  have R : ∀ u, X * (l ^ B * u) ∈ V → u ∈ boundedRatioSubalgebra hX he := fun u p => ⟨1, fun _ => B, by simpa [mul_comm, mul_left_comm] using p⟩
  obtain ⟨p, hp, q, hq, e1⟩ := exists_fraction_repr3 hXNeZero5 o top (boundedRatioSubalgebra hX he) (fun i => ⟨1, 0, by simpa [hXNeZero5] using hV i⟩) (map_log_jacobian_det D h / Θ)
  obtain ⟨P, P0, hP⟩ := exists_poly_mul_div_mem (isTranscendenceBasis_sum_elim tb (transcendence_basis_of_jacobian_ne_zero f.tb hJacNe4)) ((boundedRatioSubalgebra hX he).restrictScalars k) (by
    rintro (b | i)
    exacts [(boundedRatioSubalgebra hX he).algebraMap_mem _, R _ (hh i).1]) hp hq
  obtain ⟨γ, m⟩ := MvPolynomial.support_nonempty.2 P0
  rw [← e1] at hP
  obtain ⟨n, ν, hz⟩ := mul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => pow_mem (R (h i)⁻¹ (div_eq_mul_inv (l ^ B) (h i) ▸ (hh i).2)) (γ (.inr i) + 1)) hP
  simp only [inv_pow, Finset.prod_inv_distrib, Fin.prod_univ_one] at hz
  obtain ⟨P', γ', m', hReindex, hEq⟩ := exists_monomial_lift_support s ξ h P γ m
  have hXiProdNe : ∏ i, ξ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => g.tb.1.ne_zero (.inr (.inl i))
  have s0 : algebraMap F S (∏ b, s b) ≠ 0 := (_root_.map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun i _ => tb.1.ne_zero i)
  convert ext _ P' (algebraMap F S (∏ b, s b) * (ρ * (∏ i, ξ i) * algebraMap K S (X * (l * t) * X * v))) 1 (ν 0 + n + 1) c ((ν 0 + n + 1) * c + (ν 0 + n + 1) * w) d
    ((jacobian_sum_elim_eq_algebraMap tb f g h).trans_ne ((_root_.map_ne_zero _).2 hJacNe4)) one_pos (Nat.mod_one _) γ' m' ?_ ?_ using 1
  · simp only [jacobian_sum_elim_eq_algebraMap tb f g h, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, ← map_prod, map_div₀, map_mul, map_pow]
    field_simp
  · rw [pow_one, one_mul, one_mul]
    exact hSmulMem _ (hρ _ (by rw [add_comm, pow_add, sq]; exact mul_mem_mul (mul_mem_mul hε hX) hWitness)).2
  · have a := mul_mem_mul (mul_mem_mul (mul_mem_mul hz (pow_mem_pow V hl (n + 1))) (pow_mem_pow V hX (2 * ν 0 + 1))) (pow_mem_pow _ hWitness (ν 0 + n + 1))
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, show n + (n + 1) + (2 * ν 0 + 1) + e * (ν 0 + n + 1) = (ν 0 + n + 1) * (e + 2) by ring, mul_assoc _ _ ((X * l) ^ _), mul_assoc _ _ (X ^ _),
      show l ^ ν 0 * X ^ n * (X * l) ^ (n + 1) * X ^ (2 * ν 0 + 1) = (l * X ^ 2) ^ (ν 0 + n + 1) by ring] at a
    have b := hSmulMem ((∏ b, s b) ^ (ν 0 + n + 1) / ∏ b, s b ^ (γ (.inl b) + 1)) (mul _ _ _ _ (mul_mem_mul (hPowMem _ _ a) (scale2 one mul ht (ν 0 + n + 1))))
    simp only [_root_.pow_succ _ (γ' _), Finset.prod_mul_distrib] at hEq
    rw [div_mul_div_comm, hEq, hReindex, jacobian_sum_elim_eq_algebraMap tb f g h, map_mul, map_mul, map_mul, map_mul, cancel_factor_in_power_quotient hXiProdNe]
    simpa only [map_mul, map_div₀, map_pow, map_inv₀, mul_zero, add_zero] using b
theorem reduction_main {τ τ' : Type} {b : τ → K} {u : τ' → K} {a : K} {m w lam W q : ℕ} {X : Fin q → K} (one' : 1 ∈ Ψ 1 0) (hx : ∀ i, algebraMap K S (x i) ∈ Ψ 0 1) (hThetaNeZero6 : Θ ≠ 0) (o : 1 ∈ range x)
    (top : adjoin F (range x) = ⊤) {A : Fin q → Set K} (hA : ∀ i, A i = (· / X i) '' range x) (ch : ∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ (range u ⊆ A i ∨ ∃ (ε l : K) (h : κ → K) (B : ℕ), map_log_jacobian_det D h ≠ 0 ∧ l ≠ 0 ∧ l ∈ A i ∧
      (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧ (∀ j, l ^ B * h j ∈ A i ∧ l ^ B / h j ∈ A i) ∧ ∀ a ∈ insert 1 (range u), a / (ε * (map_log_jacobian_det D h / ∏ i, h i) / Θ) ^ m ∈ A i))
    (cast_val_of_dvd : ∀ c, ∃ e, span F (range x) ^ (c + e) ≤ span F (range (X ^ c)) * span F (range x) ^ e) (hb : ∀ i, algebraMap K S (b i) ∈ Ψ w 0)
    (hMonomialMem4 : ∀ γ : σ → ℕ, (∀ i, γ i ≤ W) → algebraMap K S a * ∏ i, ξ i ^ γ i ∈ Ψ (lam * W) 0) :
    ∃ d, ∀ J, ∀ g ∈ span F (insert 1 (range u)) ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d := by
  have := charZero_of_algebra k F
  have : ∀ i, ∃ L ≠ (0 : K), (∀ ρ c d e, (∀ v ∈ span F (range x) ^ (e + 2), ρ * algebraMap K S v ∈ Ψ c d ∧ ρ * (∏ i, ξ i) * algebraMap K S v ∈ Ψ c d) →
      ∀ v ∈ span F (range x) ^ e, ρ * algebraMap K S (L * X i ^ 2 * v) ∈ Ψ (c + 1) d) ∧ ∀ a ∈ insert 1 (range u), X i * (a / L ^ m) ∈ span F (range x) := fun i => by
    obtain ⟨hXNeZero5, hX, r⟩ := ch i
    replace hX : X i ∈ span F (range x) := subset_span hX
    have hMulSpan : ∀ z ∈ A i, X i * z ∈ span F (range x) := by
      rw [hA]
      rintro _ ⟨z, p, rfl⟩
      rw [mul_div_cancel₀ _ hXNeZero5]
      exact subset_span p
    rcases r with r | ⟨ε, l, h, B, hJacNe4, hlPos8, hMassNeZero2, r, hh, hu⟩
    · refine ⟨1, one_ne_zero, fun ρ c d e p v m => ?_, ?_⟩
      · simpa only [mul_one, one_mul, add_zero] using mul _ _ _ _ (mul_mem_mul (p _ (by rw [add_comm, pow_add]; exact mul_mem_mul (pow_mem_pow _ hX 2) m)).1 one')
      · simp only [one_pow, div_one]
        rintro _ (rfl | p)
        · rwa [mul_one]
        · exact hMulSpan _ (r p)
    obtain ⟨t, w', rfl, t0, ht, hε⟩ : ∃ t w', ε = l * t ∧ t ≠ 0 ∧ algebraMap K S t ∈ Ψ w' 0 ∧ X i * ε ∈ span F (range x) := by
      rcases r with rfl | ⟨rfl, j, r⟩
      · exact ⟨1, 0, (mul_one _).symm, one_ne_zero, by rwa [map_one], hMulSpan _ hMassNeZero2⟩
      · exact ⟨l⁻¹, w, (mul_inv_cancel₀ hlPos8).symm, inv_ne_zero hlPos8, r ▸ hb j, by rwa [mul_one]⟩
    exact ⟨_, div_ne_zero (mul_ne_zero (mul_ne_zero hlPos8 t0) (div_ne_zero hJacNe4 (Finset.prod_ne_zero_iff.2 fun j _ => (transcendence_basis_of_jacobian_ne_zero f.tb hJacNe4).1.ne_zero j))) hThetaNeZero6,
      log_jacobian_div_prod_mul_mem one mul tb f g ext (fun j => subset_span (Set.mem_range_self j)) o top hXNeZero5 hX (hMulSpan _ hMassNeZero2) ht hε (fun j => ⟨hMulSpan _ (hh j).1, hMulSpan _ (hh j).2⟩) hJacNe4, fun a p => hMulSpan _ (hu a p)⟩
  choose L hLNe4 st hg using this
  refine exists_uniform_bigraded_power_containment one mul o hx hLNe4 st (fun i z p => (span_le (p := (span F (range x)).comap (LinearMap.mulLeft F (X i / L i ^ m)))).2 (fun a r => ?_) p) cast_val_of_dvd
    fun B p => Finset.prod_pow Finset.univ B ξ ▸ hMonomialMem4 (fun _ => B) fun _ => p
  change X i / L i ^ m * a ∈ span F (range x)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact hg i a r
end UniformPoints2.BigradedPowerBounds.C
