/- Reading edition
Defines PaddedRefines and ApproxPaddedRefines via syncConfig, gives a deterministic
criterion, bounds (matrixPair 1 b' a' m).ex F 1 for injective φ on nonempty types
with 0 ≤ R and ‖q p‖ ≤ R, and proves injective cover and pack lemmas.
-/

module

public import P.Auxiliary.C.ConfigurationAttachmentRefinements
public import P.Auxiliary.D.DiagonalConfigPairEstimates

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M] [Fintype Q]
  [Fintype ι] [Fintype κ]

def attachUnit (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def paddingConfig (N' M : Type) [Fintype N'] [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) : WeightedTensorFamily (N' × Unit) :=
  (WeightedTensorFamily.basis2 N').mul (syncConfig M q δ)

def PaddedRefines (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) (e' : WeightedTensorFamily B) (e : WeightedTensorFamily A) : Prop :=
  (push (e'.mul (WeightedTensorFamily.basis2 N)) (attachUnit φ)).Reaches (e.mul (paddingConfig N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem attach_unit_injective {φ : B × N → A × N'} (hφ : Function.Injective φ) : Function.Injective (attachUnit φ) :=
  fun _ _ h => hφ (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))

omit [Fintype A] [Fintype B] in
theorem padded_refines_of_deterministic {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → EuclideanPlane) {δ : ℝ}
    {e' : WeightedTensorFamily B} {e : WeightedTensorFamily A} {ψ' ψ} (hDetSrc : IsDeterministic e' ψ') (he : IsDeterministic e ψ)
    (hInjective14 : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (hDetermined8 : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.w0 ≤ e.w0 + δ) : PaddedRefines φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (paddingConfig N' M q δ)).X l := fun β =>
    Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have hChiDeterminesBeta : ∀ β β', (∀ l, (e.mul (paddingConfig N' M q δ)).d l = 0 → χ β l = χ β' l) → β = β' := fun β β' h =>
    hφ (Prod.ext (hInjective14 _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine push_refines_of_deterministic (attach_unit_injective hφ) (hDetSrc.mul (IsDeterministic.basis2 N)) χ ?_ (fun β => ?_) (fun α x β h h₀ => ⟨β, ?_⟩)
    ?_ ?_ ?_
  · rintro (l | l | l) x
    exacts [he.wt l x, rfl, rfl]
  · have h₃ : (syncConfig M q δ).T () (fun _ => c β) = 1 := ite_eq_left fun _ _ => rfl
    exact (congrArg₂ (· * ·) (he.one _)
      ((congrArg₂ (· * ·) ((IsDeterministic.basis2 N').one (φ β).2) h₃).trans (mul_one 1))).trans (mul_one 1)
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h₂
    have h₁ := he.eq_of_T_ne_zero h₁
    have h₂ := (IsDeterministic.basis2 N').eq_of_T_ne_zero h₂
    have h₃ : ∀ u v, x (.inr (.inr u)) = x (.inr (.inr v)) := by_contra fun H => h₃ (ite_eq_right H)
    have hα : α.1 = (φ β).1 := hInjective14 _ _ fun l hl => (congrFun h₁ l).symm.trans (h₀ (.inl l) hl)
    refine ⟨Prod.ext hα (Prod.ext ((congrFun h₂ ()).symm.trans (h₀ (.inr (.inl ())) rfl)) rfl), funext ?_⟩
    rintro (l | l | l)
    · exact (congrFun h₁ l).trans (by rw [hα])
    · exact h₀ _ rfl
    · exact (h₃ l none).trans (h₀ (.inr (.inr none)) rfl)
  · rintro (l | l)
    · exact (hDetermined8 l).imp_right fun h => ⟨.inr (.inr (some _)), h.1.choose_spec⟩
    · exact .inl rfl
  · rintro (l | l) β β' h
    · rcases hDetermined8 l with h₀ | ⟨⟨p, hp⟩, h₀⟩
      · rw [hChiDeterminesBeta β β' fun l' hl' => h l' (hl'.trans h₀.symm)]
      · exact h₀ β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · rw [hChiDeterminesBeta β β' h]
  · change e'.w0 + 0 ≤ e.w0 + (0 + δ)
    rwa [add_zero, zero_add]

theorem basis_radius2 (A : Type) [Fintype A] : (WeightedTensorFamily.basis2 A).radius2 = 0 := by simp [WeightedTensorFamily.radius2, WeightedTensorFamily.basis2]

private theorem padding_config_radius_le {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (δ : ℝ) :
    (paddingConfig N' M q δ).radius2 ≤ R := by
  rw [paddingConfig, WeightedTensorFamily.radius_mul, basis_radius2]
  exact max_le hR (Real.iSup_le (sync_config_d_norm_le hR hq δ) hR)

theorem system_ex_le_of_padded_refines (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → WeightedTensorFamily B} {a' : ι → WeightedTensorFamily B} {b : κ → WeightedTensorFamily A} {a : ι → WeightedTensorFamily A} (hb : ∀ k, PaddedRefines φ M q δ (b' k) (b k))
    (ha : ∀ i, PaddedRefines φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).radius2 ≤ R) (ra' : ∀ i, (a' i).radius2 ≤ R)
    (hRadiusB : ∀ k, (b k).radius2 ≤ R) (hRadiusA : ∀ i, (a i).radius2 ≤ R) (m : Matrix κ ι ℚ) :
    (matrixPair 1 b' a' m).ex F 1 ≤ (matrixPair 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) + 2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  have up := (matrix_pair_kronecker_estimate F (s := 1) one_pos b' a' m (fun _ : Unit => WeightedTensorFamily.basis2 N) (fun _ : Unit => WeightedTensorFamily.basis2 N) 1
    hR rb' ra' (fun _ => (basis_radius2 N).trans_le hR) fun _ => (basis_radius2 N).trans_le hR).1
  have down := (matrix_pair_kronecker_estimate F (s := 1) one_pos b a m (fun _ : Unit => paddingConfig N' M q δ)
    (fun _ : Unit => paddingConfig N' M q δ) 1 hR hRadiusB hRadiusA (fun _ => padding_config_radius_le hR hq δ) fun _ => padding_config_radius_le hR hq δ).2
  have mid := WeightedTensor.Reaches.ex_le F (matrix_pair_mono (s := 1) (fun k : κ × Unit => hb k.1) (fun i : ι × Unit => ha i.1)
    (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) one_pos
  have cat : (pair2 1 (paddingConfig N' M q δ) (paddingConfig N' M q δ)).ex F 1 ≤
      Real.exp ((2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) / 1) := by
    rw [paddingConfig, pair_ex_mul, ex_identity_pair_eq_one F zero_le_one, one_mul]
    exact sync_pair_ex_le_exp F hR hq δ one_pos
  rw [ex_unit_matrix_eq_pair, ex_identity_pair_eq_one F zero_le_one, mul_one, ex_eq_exp_card_mul_push F (attach_unit_injective hφ)] at up
  rw [ex_unit_matrix_eq_pair] at down
  refine up.trans ((mul_le_mul_of_nonneg_left (mid.trans (down.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cat (WeightedTensor.ex_nonneg _ _ _)) (Real.exp_pos _).le))) (Real.exp_pos _).le).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_unique, mul_one, one_mul, div_one, Nat.cast_mul, Real.exp_add]
  ring

def ControlledApprox (R : ℝ) (e' e : WeightedTensorFamily A) : Prop := ∃ f, e'.IsBoundedAttach R f ∧ f.IsAttachRefinement e

theorem ControlledApprox.up {R : ℝ} {e' e : WeightedTensorFamily A} (h : ControlledApprox R e' e) (c : ℝ) : ControlledApprox R (e'.up c) (e.up c) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.up c, h₂.up c⟩

theorem ControlledApprox.mul {R : ℝ} {e' e : WeightedTensorFamily A} {f' f : WeightedTensorFamily B} (h : ControlledApprox R e' e) (h' : ControlledApprox R f' f) :
    ControlledApprox R (e'.mul f') (e.mul f) :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, h₁', h₂'⟩ := h'
  ⟨_, h₁.mul h₁', h₂.mul h₂'⟩

def ApproxPaddedRefines (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ R : ℝ) (e' : WeightedTensorFamily B) (e : WeightedTensorFamily A) : Prop :=
  ∃ f' f, e'.Reaches f' ∧ PaddedRefines φ M q δ f' f ∧ ControlledApprox R f e ∧ f'.radius2 ≤ R ∧ f.radius2 ≤ R

theorem system_ex_le_of_approx_padded (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → WeightedTensorFamily B} {a' : ι → WeightedTensorFamily B} {b : κ → WeightedTensorFamily A} {a : ι → WeightedTensorFamily A} (hb : ∀ k, ApproxPaddedRefines φ M q δ R (b' k) (b k))
    (ha : ∀ i, ApproxPaddedRefines φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤ D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (matrixPair 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) * (matrixPair 1 b a m).ex F 1 := by
  choose b₁ b₂ hb₁ hb₂ hBoundedB hRadiusB1 hRadiusB2 using hb
  choose a₁ a₂ ha₁ ha₂ ha₃ hRadiusA1 hRadiusA2 using ha
  choose b₃ hBoundedB hRefines2 using hBoundedB
  choose a₃ ha₃ hRefinesA using ha₃
  have h₁ := WeightedTensor.Reaches.ex_le F (matrix_pair_mono (s := 1) hb₁ ha₁ m) one_pos
  have h₂ := system_ex_le_of_padded_refines F hφ hR hq hb₂ ha₂ hRadiusB1 hRadiusA1 hRadiusB2 hRadiusA2 m
  have h₃ := ex_le_of_bounded F (s := 1) one_pos hR hBoundedB ha₃ m
  have h₄ := ex_le_of_refines F (s := 1) one_pos hRefines2 hRefinesA m
  refine h₁.trans (h₂.trans ((mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_right h₄
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_))
  rw [mul_assoc, mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (WeightedTensor.ex_nonneg _ _ _)
  have := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 2 * Real.pi * R)
  linarith

omit [Fintype A] [Fintype B] in
theorem exists_injective_cover_of_card_ge {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧ ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  choose f hf using fun x => Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin lo).trans_le (h x))
  choose ω hω using fun (β : B × Fin lo) => (hS _ _).1 (mem_coe.1 (hf β.1 ⟨β.2, rfl⟩))
  refine ⟨fun β => (ω β, f β.1 β.2), ?_, hω⟩
  rintro ⟨x, r⟩ ⟨x', r'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : x = x' := (hω (x, r)).symm.trans (by rw [h₁, h₂]; exact hω (x', r'))
  exact Prod.ext rfl ((f x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem exists_injective_pack_of_card_le {m hi : ℕ} (τ : Fin m → A → B) (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧ ∀ β, (φ β).1 = τ β.2 β.1 := by
  have f : ∀ x, S x ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using h x)).some
  have key : ∀ x x' c c', x = x' → f x c = f x' c' → c.1 = c'.1 := by
    rintro x _ c c' rfl H
    rw [(f x).injective H]
  refine ⟨fun β => (τ β.2 β.1, f _ ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_, fun _ => rfl⟩
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : c = c' := key _ _ _ _ h₁ h₂
  exact Prod.ext (hτ c h₁) rfl

end AuxiliaryTheory.PlanarValuation.Transfer2
