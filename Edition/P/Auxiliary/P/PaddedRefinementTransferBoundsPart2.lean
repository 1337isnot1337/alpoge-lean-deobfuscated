/- Reading edition
Introduces padded and approximately padded refinements through injective reindexings,
proves they hold for deterministic data, and bounds system expectations by explicit
logarithmic cardinality, padding and radius penalties.
-/

module

public import P.Auxiliary.A.AttachRefinementExpectationBoundsPart2
public import P.Auxiliary.E.ExplicitConfigExpectationBoundsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M]
  [Fintype Q] [Fintype ι] [Fintype κ]

def attachUnit (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def paddingConfig (N' M : Type) [Fintype N'] [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) : Compatibility (N' × Unit) :=
  (Compatibility.basis2 N').mul (syncConfig M q δ)

def AdmissibleCondition (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) (e' : Compatibility B)
    (e : Compatibility A) : Prop :=
  (push (e'.mul (Compatibility.basis2 N)) (attachUnit φ)).Reaches (e.mul (paddingConfig N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem attach_unit_injective {φ : B × N → A × N'} (hφ : Function.Injective φ) :
    Function.Injective (attachUnit φ) := by
  intro β β' h
  simp only [attachUnit, Prod.mk.injEq] at h
  exact hφ (Prod.ext h.1 h.2.1)

omit [Fintype A] [Fintype B] in
theorem padded_refines_of_deterministic {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → EuclideanPlane)
    {δ : ℝ}
    {e' : Compatibility B} {e : Compatibility A} {ψ' ψ} (hOneLeE4 : IsDeterministic e' ψ') (he : IsDeterministic e ψ)
    (hPsiZeroCoordsInjective : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (hDetermined8 : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.w0 ≤ e.w0 + δ) : AdmissibleCondition φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (paddingConfig N' M q δ)).X l :=
    fun β => Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have hCharAgree : ∀ β β', (∀ l, (e.mul (paddingConfig N' M q δ)).d l = 0 → χ β l = χ β' l) →
      β = β' :=
    fun β β' h => hφ (Prod.ext (hPsiZeroCoordsInjective _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine push_refines_of_deterministic (attach_unit_injective hφ) (hOneLeE4.mul (IsDeterministic.basis2 N)) χ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (l | ⟨⟩ | o) x
    exacts [he.wt l x, rfl, rfl]
  · intro β
    simp [χ, attachUnit, paddingConfig, Compatibility.mul, he.one, Compatibility.basis2, syncConfig]
  · rintro ⟨α, n', ⟨⟩⟩ x' β₀ hx h0
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hx
    obtain ⟨h₃, h₄⟩ := mul_ne_zero_iff.1 h₂
    have hψ := he.eq_of_T_ne_zero h₁
    have hn := congrFun ((IsDeterministic.basis2 N').eq_of_T_ne_zero h₃) ()
    have hu : ∀ u v : Option Q, @Eq M (x' (.inr (.inr u))) (x' (.inr (.inr v))) := by
      simpa [syncConfig] using h₄
    have hα : α = (φ β₀).1 :=
      hPsiZeroCoordsInjective _ _ fun l hl => (congrFun hψ l).symm.trans (h0 (.inl l) hl)
    have hn' : n' = (φ β₀).2 := hn.symm.trans (h0 (.inr (.inl ())) rfl)
    subst hα hn'
    refine ⟨β₀, rfl, funext ?_⟩
    rintro (l | ⟨⟩ | o)
    · exact congrFun hψ l
    · exact h0 _ rfl
    · exact (hu o none).trans (h0 (.inr (.inr none)) rfl)
  · rintro (l | ⟨⟩)
    · rcases hDetermined8 l with hl | ⟨⟨p, hp⟩, -⟩
      exacts [.inl hl, .inr ⟨.inr (.inr (some p)), hp⟩]
    · exact .inl rfl
  · rintro (l | ⟨⟩) β β' h
    · rcases hDetermined8 l with hl | ⟨⟨p, hp⟩, hl⟩
      · obtain rfl := hCharAgree β β' fun l' hl' => h l' (hl'.trans hl.symm)
        rfl
      · exact hl β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · obtain rfl := hCharAgree β β' h
      rfl
  · simpa [paddingConfig, Compatibility.mul, Compatibility.basis2, syncConfig] using hw

theorem basis_radius2 (A : Type) [Fintype A] : (Compatibility.basis2 A).radius2 = 0 := by
  simp [Compatibility.radius2, Compatibility.basis2]

private theorem padding_config_radius_le {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (δ : ℝ) :
    (paddingConfig N' M q δ).radius2 ≤ R := by
  rw [paddingConfig, Compatibility.radius_mul, basis_radius2]
  exact max_le hR (Real.iSup_le (sync_config_d_norm_le hR hq δ) hR)

theorem system_ex_le_of_padded_refines (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → Compatibility B} {a' : ι → Compatibility B} {b : κ → Compatibility A}
    {a : ι → Compatibility A} (hb : ∀ k, AdmissibleCondition φ M q δ (b' k) (b k))
    (ha : ∀ i, AdmissibleCondition φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).radius2 ≤ R)
    (ra' : ∀ i, (a' i).radius2 ≤ R)
    (channelSide : ∀ k, (b k).radius2 ≤ R) (hZero5 : ∀ i, (a i).radius2 ≤ R) (m : Matrix κ ι ℚ) :
    (matrixPair 1 b' a' m).ex F 1 ≤ (matrixPair 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) +
        2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  classical
  have hN : ∀ _ : Unit, (Compatibility.basis2 N).radius2 ≤ R := fun _ => (basis_radius2 N).trans_le hR
  have hP : ∀ _ : Unit, (paddingConfig N' M q δ).radius2 ≤ R := fun _ => padding_config_radius_le hR hq δ
  have hp : (matrixPair 1 (fun _ : Unit => paddingConfig N' M q δ) (fun _ : Unit => paddingConfig N' M q δ)
      1).ex F 1 ≤
      Real.exp (2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) := by
    rw [ex_unit_matrix_eq_pair, paddingConfig, pair_ex_mul, ex_identity_pair_eq_one F zero_le_one, one_mul]
    exact (sync_pair_ex_le_exp F (s := 1) (M := M) hR hq δ one_pos).trans_eq (by simp)
  obtain ⟨h1, -⟩ := matrix_pair_kronecker_estimate F one_pos b' a' m (fun _ : Unit => Compatibility.basis2 N)
    (fun _ : Unit => Compatibility.basis2 N) 1 hR rb' ra' hN hN
  obtain ⟨-, h2⟩ := matrix_pair_kronecker_estimate F one_pos b a m (fun _ : Unit => paddingConfig N' M q δ)
    (fun _ : Unit => paddingConfig N' M q δ) 1 hR channelSide hZero5 hP hP
  rw [ex_unit_matrix_eq_pair, ex_identity_pair_eq_one F zero_le_one, mul_one,
    ex_eq_exp_card_mul_push F (attach_unit_injective hφ)] at h1
  have h3 := WeightedTensor.Reaches.ex_le F (matrix_pair_mono (s := 1) (fun k : κ × Unit => hb k.1)
    (fun i : ι × Unit => ha i.1) (Matrix.kroneckerMap (· * ·) m 1)) one_pos
  refine (h1.trans (mul_le_mul_of_nonneg_left (h3.trans (h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (WeightedTensor.ex_nonneg F 1 _)) (Real.exp_pos _).le)))
    (Real.exp_pos _).le)).trans_eq ?_
  simp [Real.exp_add]
  ring

def ControlledApprox (R : ℝ) (e' e : Compatibility A) : Prop := ∃ f, e'.IsBoundedAttach R f ∧ f.IsAttachRefinement e

theorem ControlledApprox.up {R : ℝ} {e' e : Compatibility A} (h : ControlledApprox R e' e) (c : ℝ) :
    ControlledApprox R (e'.up c) (e.up c) :=
  let ⟨f, h₁, h₂⟩ := h
  ⟨f.up c, h₁.up c, h₂.up c⟩

theorem ControlledApprox.mul {R : ℝ} {e' e : Compatibility A} {f' f : Compatibility B} (h : ControlledApprox R e' e) (h' : ControlledApprox R f' f) :
    ControlledApprox R (e'.mul f') (e.mul f) :=
  let ⟨g, h₁, h₂⟩ := h
  let ⟨g', h₁', h₂'⟩ := h'
  ⟨g.mul g', h₁.mul h₁', h₂.mul h₂'⟩

def ApproxPaddedRefines (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ R : ℝ) (e' : Compatibility B)
    (e : Compatibility A) : Prop :=
  ∃ f' f, e'.Reaches f' ∧ AdmissibleCondition φ M q δ f' f ∧ ControlledApprox R f e ∧ f'.radius2 ≤ R ∧ f.radius2 ≤ R

theorem system_ex_le_of_approx_padded (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → Compatibility B} {a' : ι → Compatibility B} {b : κ → Compatibility A}
    {a : ι → Compatibility A} (hb : ∀ k, ApproxPaddedRefines φ M q δ R (b' k) (b k))
    (ha : ∀ i, ApproxPaddedRefines φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤
      D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (matrixPair 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) *
        (matrixPair 1 b a m).ex F 1 := by
  choose fbPrime fb hb1 hb2 hBBound hbPadding hMulLe3 using hb
  choose fa' fa hA7 haAux6 haLower2 ha4 haMulLe using ha
  choose gb hgbBounded hgbRefines using hBBound
  choose ga haSix2 hPowSeven2 using haLower2
  have e1 := WeightedTensor.Reaches.ex_le F (matrix_pair_mono (s := 1) hb1 hA7 m) one_pos
  have e2 := system_ex_le_of_padded_refines F hφ hR hq hb2 haAux6 hbPadding ha4 hMulLe3 haMulLe m
  have hBoundR := ex_le_of_bounded F (s := 1) one_pos hR hgbBounded haSix2 m
  have hBoundAux := ex_le_of_refines F (s := 1) one_pos hgbRefines hPowSeven2 m
  refine (e1.trans (e2.trans (mul_le_mul_of_nonneg_right (hBoundR.trans
    (mul_le_mul_of_nonneg_right hBoundAux (Real.exp_pos _).le)) (Real.exp_pos _).le))).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (WeightedTensor.ex_nonneg F 1 _)).trans_eq
    (mul_comm _ _)
  linarith [mul_le_mul_of_nonneg_left hμ (mul_nonneg Real.two_pi_pos.le hR)]

omit [Fintype A] [Fintype B] in
theorem exists_injective_cover_of_card_ge {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧
      ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  classical
  choose g hg using fun x => Function.Embedding.exists_of_card_le_finset (α := Fin lo) (s := S x)
    (by simpa using h x)
  choose ω hω using fun x i => (hS x (g x i)).1 (hg x ⟨i, rfl⟩)
  refine ⟨fun β => (ω β.1 β.2, g β.1 β.2), ?_, fun β => hω β.1 β.2⟩
  rintro ⟨x, i⟩ ⟨x', i'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : x = x' := by rw [← hω x i, ← hω x' i', h₁, h₂]
  exact Prod.ext rfl ((g x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem exists_injective_pack_of_card_le {m hi : ℕ} (τ : Fin m → A → B)
    (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x)
    (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧
      ∀ β, (φ β).1 = τ β.2 β.1 := by
  classical
  have em : ∀ x, {c // c ∈ S x} ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa using h x)).some
  refine ⟨fun β => (τ β.2 β.1, em (τ β.2 β.1) ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_,
    fun _ => rfl⟩
  have key : ∀ x y (_ : x = y) (u : {c // c ∈ S x}) (v : {c // c ∈ S y}), em x u = em y v →
      (u : Fin m) = v := by
    rintro x _ rfl u v huv
    exact congrArg Subtype.val ((em x).injective huv)
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : c = c' := key _ _ h₁ _ _ h₂
  exact Prod.ext (hτ c h₁) rfl

end AuxiliaryTheory.PlanarValuation.Transfer2
