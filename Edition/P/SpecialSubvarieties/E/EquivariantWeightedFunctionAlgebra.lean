/- Reading edition
Defines analytic functions twisted by a character under unipotent translation, adds weight
and growth bounds, and proves closure under constants, products, powers, sums and
homogeneous polynomials.
-/

import P.SpecialSubvarieties.T.ThetaDataAxiomsAndReductions
import P.Shimura.A.AutomorphicFormsFromTaggedFunctions
import P.SpecialPoints.R.RationalHeightArithmetic

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.S MixedShimura3.EmbeddingCompatibility MixedShimura3.LocalUniformization MixedShimura3.MixedDatum MvPolynomial
open MixedShimura2 (hSignSq local_rules)
open PureShimura2.EntrywiseAnalyticAt (blockMinGram domainActionMatrix)
variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {χ χ' : Vec2 n ℚ} {φ φ' : Vec2 n ℂ → ℂ} {Γ : Subgroup (IntGL n)}

theorem cut_out_of_separating_forms {δ V} (h : V ⊆ hermitianDomain2 D μ₀) (k : ∀ μ ∈ hermitianDomain2 D μ₀, μ ∉ V → ∃ F ∈ formsLe2 D μ₀ Γ δ, F μ ≠ 0 ∧ ∀ ν ∈ V, F ν = 0) :
    CutOutInWeight2 D μ₀ Γ δ V := ⟨{F ∈ formsLe2 D μ₀ Γ δ | ∀ ν ∈ V, F ν = 0}, fun _ => And.left, Set.ext fun μ =>
  ⟨fun m => ⟨h m, fun _ p => p.2 μ m⟩, fun m => by_contra fun c => let ⟨F, a, b, d⟩ := k μ m.1 c; b (m.2 F ⟨a, d⟩)⟩⟩
structure CharacterEquivariant (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (χ : Vec2 n ℚ) (φ : Vec2 n ℂ → ℂ) : Prop where
  ho : ∃ f : Frame2 D μ₀ → ℂ, ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  finiteIndex : ∀ s ∈ G D ℂ 2, ∀ μ ∈ hermitianDomain2 D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = MixedShimura2.hIdem4 (splitting_map ℂ χ ⬝ᵥ s) * φ μ
theorem CharacterEquivariant.mul (h : CharacterEquivariant D μ₀ χ φ) (h' : CharacterEquivariant D μ₀ χ' φ') : CharacterEquivariant D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩, fun s a μ m => by
      rw [h.finiteIndex s a μ m, h'.finiteIndex s a μ m, show splitting_map ℂ (χ + χ') = splitting_map ℂ χ + splitting_map ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        MixedShimura2.hIdem4, MixedShimura2.hIdem4, MixedShimura2.hIdem4, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
def HasBoundedDenominator5 (w i : ℕ) (χ : Vec2 n ℚ) : Prop := ∀ k, ∃ z : ℤ, z.natAbs ≤ i * (w * w.factorial) ∧ χ k = z / (w.factorial : ℕ)
theorem hqPos2 (w i : ℕ) : HasBoundedDenominator5 w i (0 : Vec2 n ℚ) := fun _ => ⟨0, Nat.zero_le _, by simp⟩
theorem hqLower {w : ℕ} (h : ∀ k, PureShimuraBounds2.HeightAtMost2 w (χ k)) : HasBoundedDenominator5 w 1 χ := fun k => by
  obtain ⟨a, d, p, d0, q, e⟩ := PureShimuraBounds2.B.heightAtMost_iff.1 (h k)
  obtain ⟨c, b⟩ := Nat.dvd_factorial d0 q
  have c0 : c ≠ 0 := right_ne_zero_of_mul (b ▸ w.factorial_ne_zero)
  refine ⟨a * c, by
    rw [Int.natAbs_mul, Int.natAbs_natCast, one_mul]; exact Nat.mul_le_mul p (b ▸ Nat.le_mul_of_pos_left c d0), ?_⟩
  rw [e, b, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 c0)]
section
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] (D μ₀) (u : Vec2 n ℂ → κ → ℂ) (v : Vec2 n ℂ → κ' → ℂ) (w : ℕ)
structure AdmissibleSubspaceSequence (i j : ℕ) (χ : Vec2 n ℚ) (φ : Vec2 n ℂ → ℂ) : Prop where
  hFiberDistSq : CharacterEquivariant D μ₀ χ φ
  ht : HasBoundedDenominator5 w i χ
  law : ∀ μ μ' (s s' : ℂ), u μ = s • u μ' → v μ = s' • v μ' → φ μ = s ^ i * s' ^ j * φ μ'
  rowSchedule : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ, ‖φ μ‖ ≤ C * ‖u μ‖ ^ i * ‖v μ‖ ^ j
variable {D μ₀ u v w} {i j i' j' k : ℕ} {ι : Type}
theorem AdmissibleSubspaceSequence.c (c : ℂ) : AdmissibleSubspaceSequence D μ₀ u v w 0 0 0 fun _ => c :=
  ⟨⟨(TaggedIndex.c c).ho, (TaggedIndex.c c).finiteIndex⟩, hqPos2 w 0, fun _ _ _ _ _ _ => by simp, ‖c‖, norm_nonneg c, fun _ => by simp⟩
theorem AdmissibleSubspaceSequence.mul (h : AdmissibleSubspaceSequence D μ₀ u v w i j χ φ) (h' : AdmissibleSubspaceSequence D μ₀ u v w i' j' χ' φ') :
    AdmissibleSubspaceSequence D μ₀ u v w (i + i') (j + j') (χ + χ') fun μ => φ μ * φ' μ := by
  obtain ⟨C, p, b⟩ := h.rowSchedule
  obtain ⟨C', p', b'⟩ := h'.rowSchedule
  refine ⟨h.hFiberDistSq.mul h'.hFiberDistSq, fun k => ?_, fun μ μ' s s' x y => by rw [h.law μ μ' s s' x y, h'.law μ μ' s s' x y]; ring, C * C',
    mul_nonneg p p', fun μ => (norm_mul_le _ _).trans ((mul_le_mul (b μ) (b' μ) (norm_nonneg _) (by positivity)).trans_eq (by ring))⟩
  obtain ⟨z, x, y⟩ := h.ht k
  obtain ⟨z', x', y'⟩ := h'.ht k
  exact ⟨z + z', (Int.natAbs_add_le _ _).trans ((add_le_add x x').trans_eq (add_mul _ _ _).symm), by
    rw [Pi.add_apply, y, y', Int.cast_add, add_div]⟩
theorem AdmissibleSubspaceSequence.pow (h : AdmissibleSubspaceSequence D μ₀ u v w i j χ φ) (k : ℕ) : AdmissibleSubspaceSequence D μ₀ u v w (k * i) (k * j) (k • χ) fun μ => φ μ ^ k := by
  induction k with
  | zero => simpa using AdmissibleSubspaceSequence.c 1
  | succ k integrable_fderiv_smul => simpa only [pow_succ, succ_nsmul, Nat.succ_mul] using integrable_fderiv_smul.mul h
theorem AdmissibleSubspaceSequence.sum2 (q : HasBoundedDenominator5 w i χ) (t : Finset ι) {φ : ι → Vec2 n ℂ → ℂ} (h : ∀ x ∈ t, AdmissibleSubspaceSequence D μ₀ u v w i j χ (φ x)) :
    AdmissibleSubspaceSequence D μ₀ u v w i j χ fun μ => ∑ x ∈ t, φ x μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (AdmissibleSubspaceSequence D μ₀ u v w i j χ) (fun _ _ h h' => ⟨⟨h.hFiberDistSq.ho.elim fun f p => h'.hFiberDistSq.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩,
      fun s a μ m => by rw [Pi.add_apply, h.hFiberDistSq.finiteIndex s a μ m, h'.hFiberDistSq.finiteIndex s a μ m, Pi.add_apply, mul_add]⟩, q,
      fun μ μ' s s' x y => by rw [Pi.add_apply, h.law μ μ' s s' x y, h'.law μ μ' s s' x y, Pi.add_apply, mul_add],
      h.rowSchedule.elim fun C b => h'.rowSchedule.elim fun C' b' => ⟨C + C', add_nonneg b.1 b'.1, fun μ =>
        (norm_add_le_of_le (b.2 μ) (b'.2 μ)).trans_eq (by ring)⟩⟩)
    ⟨⟨(TaggedIndex.c 0).ho, fun _ _ _ _ => (mul_zero _).symm⟩, q, fun _ _ _ _ _ _ => (mul_zero _).symm, 0, le_rfl, fun _ => by simp⟩ h
variable {χ : ι → Vec2 n ℚ} {φ : ι → Vec2 n ℂ → ℂ} (h : ∀ x, AdmissibleSubspaceSequence D μ₀ u v w i j (χ x) (φ x))
include h
theorem AdmissibleSubspaceSequence.degree_le_of_bounded_shear (β : ι → ℕ) (t : Finset ι) :
    AdmissibleSubspaceSequence D μ₀ u v w ((∑ x ∈ t, β x) * i) ((∑ x ∈ t, β x) * j) (∑ x ∈ t, β x • χ x) fun μ => ∏ x ∈ t, φ x μ ^ β x := by
  induction t using Finset.cons_induction with
  | empty => simpa using AdmissibleSubspaceSequence.c 1
  | cons x t _ ih => simpa only [Finset.sum_cons, Finset.prod_cons, add_mul] using ((h x).pow _).mul ih
theorem AdmissibleSubspaceSequence.admissibleSubspaceSequence_monomial {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) {β} (m : β ∈ P.support) : AdmissibleSubspaceSequence D μ₀ u v w (k * i) (k * j)
    (∑ x ∈ β.support, β x • χ x) fun μ => P.coeff β * ∏ x ∈ β.support, φ x μ ^ β x := by
  simpa only [zero_add, ← hP.degree_eq_sum_deg_support m] using (AdmissibleSubspaceSequence.c _).mul (AdmissibleSubspaceSequence.degree_le_of_bounded_shear h β β.support)
theorem AdmissibleSubspaceSequence.eval2 {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) (h' : AdmissibleSubspaceSequence D μ₀ u v w i' j' χ' φ') :
    ∃ (s : Finset (Vec2 n ℚ)) (ψ : Vec2 n ℚ → Vec2 n ℂ → ℂ), (∀ c ∈ s, AdmissibleSubspaceSequence D μ₀ u v w (k * i + i') (k * j + j') c (ψ c)) ∧
      ∀ μ, ∑ c ∈ s, ψ c μ = eval (φ · μ) P * φ' μ := by
  classical
  let f := fun β : ι →₀ ℕ => ∑ x ∈ β.support, β x • χ x + χ'
  refine ⟨P.support.image f, fun c μ => ∑ β ∈ P.support.filter (f · = c), (P.coeff β * ∏ x ∈ β.support, φ x μ ^ β x) * φ' μ,
    Finset.forall_mem_image.2 fun β m => .sum2 ((AdmissibleSubspaceSequence.admissibleSubspaceSequence_monomial h hP m).mul h').ht _ fun β' m' => ?_, fun μ => by
      rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem f m, eval_eq, Finset.sum_mul]⟩
  exact (congrArg (AdmissibleSubspaceSequence D μ₀ u v w _ _ · _) (Finset.mem_filter.1 m').2).mp ((AdmissibleSubspaceSequence.admissibleSubspaceSequence_monomial h hP (Finset.mem_filter.1 m').1).mul h')
end
theorem fHigh {k f} (h : IsForm2 D μ₀ Γ k χ f) : IsForm2 D.trivialValue2 μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem analytic_at_eval_poly {a b : Type} [Fintype a] [Fintype b] (s : MvPolynomial (a × b) ℂ) (F : a → b → ℂ) :
    AnalyticAt ℂ (fun F : a → b → ℂ => evalMatrix2 s (of F)) F := by
  simpa only [evalMatrix2, coe_aeval_eq_eval, aeval_eq_eval, of_apply] using AnalyticAt.aeval_mvPolynomial (f := fun (F : a → b → ℂ) (i : a × b) => F i.1 i.2)
    (fun i => ((ContinuousLinearMap.proj i.2).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => b → ℂ) i.1)).analyticAt F) s
theorem le_one_add_of_sq_le {y z : ℝ} (h : y ^ 2 ≤ z) : y ≤ 1 + z := by nlinarith [sq_nonneg (y - 1), sq_nonneg y]
variable (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (idealUnit : domainAutomorphismProperties) (h₀ : μ₀ ∈ periodPoints2 D) {g r : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
include a idealUnit h₀
include x in
theorem equivariant_zero_of_holomorphic {θ} (h : B.D.IsHolomorphicAtIdentity θ) : CharacterEquivariant D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.holomorphic_axioms_of_frame B.D).2.1 θ h).2.1
  refine ⟨holomorphic (fun k => (frame_entries_definable e a.G.f.hCoefficientNorm a.l.hML2 a.l.hMFourth idealUnit h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (point2 e m).2.1, rfl⟩, (q _ (point2 e m).2.1).symm⟩, fun s h μ m => ?_⟩
  rw [(shift e a.G.f.hCoefficientNorm a.l.hML2 a.l.hMFourth idealUnit h₀ m ((G D ℂ 2).neg_mem h)).1, expTwoPiI_zero_char, one_mul]
end ShimuraComponentBounds.IsProductDecomp
