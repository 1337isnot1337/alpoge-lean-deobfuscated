/- Reading edition
Shows that a self-centralizing abelian subalgebra of a Killing Lie algebra has a finite
basis. It also builds faithful representations attached to nonzero minuscule weights whose
Cartan elements have eigenvalue differences at most one.
-/

import P.PureShimura.G.GradingFiltrationReductions
import P.PureShimura.T.ToolkitAndPeriodRepresentations
import P.PureShimura.M.MinusculeWeightOrbitBounds
import P.PureShimura.C.CartanGeneratorsAndSimplicity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A.K
open Matrix PureShimura2.L PureShimura2.Lie Complex PureShimura2.LT.M
def AuxiliaryBounds {k : ℕ} (M : SquareMatrix k ℂ) : Prop := ∀ c ∈ spectrum ℂ M, ∀ c' ∈ spectrum ℂ M, ∀ z : ℤ, c - c' = z → z ≤ 1
section
open LieAlgebra LieSubalgebra
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ}
theorem exists_basis2 [IsKilling ℂ 𝔤] (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) :
    ∃ r, Nonempty (Basis (Fin r) H) := by
  classical
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => a' y fun x k =>
    a x k _ ((mem_normalizer_iff' H y).1 m x k)) H.le_normalizer⟩
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (Basis ι H) :=
    ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  let g := (Fintype.equivFin ι).symm
  exact ⟨_, ⟨⟨b.A.submatrix g g, b.h ∘ g, b.e ∘ g, b.f ∘ g, by rw [g.surjective.range_comp]; exact b.cartan_eq_lieSpan,
    by rw [g.surjective.range_comp, g.surjective.range_comp]; exact b.span_ef, b.linInd.comp g g.injective,
    nondegenerate_iff_det_ne_zero.2 (by rw [det_submatrix_equiv_self]; exact nondegenerate_iff_det_ne_zero.1 b.nondegen),
    fun _ => b.sl2 _, fun _ _ => b.lie_h_h _ _, fun _ _ => b.lie_h_e _ _, fun _ _ => b.lie_h_f _ _,
    fun _ _ d => b.lie_e_f_ne _ _ (g.injective.ne d)⟩⟩⟩
variable (b : Basis (Fin r) H)
theorem exists_weights_of_cube_eq [IsKilling ℂ 𝔤] (x : H) (e : ∀ (c : ℂ) (y : 𝔤), y ≠ 0 → ⁅x.1, y⁆ = c • y → c ^ 3 = c) :
    ∃ μ, isMinuscule b.A μ ∧ (∀ i, ⁅x.1, b.e i⁆ = μ i • b.e i) ∧ (μ = 0 → ∀ y : 𝔤, ⁅x.1, y⁆ = 0) := by
  have k : ∀ c : ℂ, c ^ 3 = c → ∃ z : ℤ, |z| ≤ 1 ∧ c = z := fun c t => by
    rcases mul_eq_zero.1 (show c * (c * c - 1) = 0 by linear_combination t) with u | u
    exacts [⟨0, by simp, by simp [u]⟩, (mul_self_eq_one_iff.1 (sub_eq_zero.1 u)).elim (fun u => ⟨1, by simp, by simp [u]⟩)
      fun u => ⟨-1, by simp, by simp [u]⟩]
  have l : ∀ i, ⁅x.1, b.e i⁆ = b.baseSupp i x • b.e i := fun i => (b.baseSupp_apply_smul_e i x).symm
  choose μ m0 m using fun i => k _ (e _ _ (b.sl2 i).e_ne_zero (l i))
  refine ⟨μ, fun v t => ?_, fun i => by rw [l, m, Int.cast_smul_eq_zsmul], fun z y => (lieSpan_le (K := ⟨LinearMap.ker (LieAlgebra.ad ℂ 𝔤 x.1),
    fun {u v} (s : ⁅x.1, u⁆ = 0) (t : ⁅x.1, v⁆ = 0) => show ⁅x.1, ⁅u, v⁆⁆ = 0 by rw [leibniz_lie, s, t]; simp⟩)).2 ?_
    (b.span_ef.ge (LieSubalgebra.mem_top y))⟩
  · obtain ⟨y, hYSpec, s⟩ := exists_root_vector_of_isRoot b id t
    obtain ⟨z, hZSpec, hZEq⟩ := k _ (e _ y hYSpec (s x))
    simp only [id, m] at hZEq
    rwa [show v ⬝ᵥ μ = z by rw [dotProduct]; exact_mod_cast hZEq]
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (l i).trans (by simp [m, z])
    · exact (b.symm.baseSupp_apply_smul_e i x).symm.trans (by simp [m, z])
theorem exists_faithful_rep_spectral_gap [IsSimple ℂ 𝔤] (hFinMod : DefiningMatrixHeightBound) {ϖ : Fin r → ℤ} (w : isNonzeroMinuscule b.A ϖ) : ∃ (k : ℕ) (ρ : 𝔤 →ₗ[ℂ] SquareMatrix k ℂ),
    (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ (∀ y, ρ y = 0 → y = 0) ∧
      ∀ x ∈ H, ∀ μ : Fin r → ℤ, (∀ i, ⁅x, b.e i⁆ = μ i • b.e i) → ExplicitAbc b.A ϖ μ → AuxiliaryBounds (ρ x) := by
  obtain ⟨s, ρ, s1, s2, hRhoSpec⟩ := hFinMod 𝔤 H r b ϖ w
  let φ := reindexAlgEquiv ℂ ℂ (Fintype.equivFin s)
  have hWeightInduction : ∀ P : (Fin r → ℤ) → (Fin r → ℤ) → Prop, (∀ p, P p p) → (∀ i (p q : s), ρ (b.e i) p q = 1 → q.1 = p.1 + Pi.single i 1 →
      P p q ∧ P q p) → ∀ m i, IsInvariantFamily b.A ϖ m → P (m + Pi.single i ((ϖ - m ᵥ* b.A) i)) m := fun P p1 p2 m i o => by
    have o' := (s1 _).2 (o.s m i)
    have t := fun (p q : s) e => p2 i p q (by rw [(hRhoSpec i).1, of_apply, if_pos e]) e
    rcases Int.abs_le_one_iff.1 (abs_coord_le_one w.2 o i) with k | k | k <;> rw [k] at o' ⊢
    exacts [by simpa using p1 m, (t ⟨m, (s1 m).2 o⟩ ⟨_, o'⟩ rfl).2, (t ⟨_, o'⟩ ⟨m, (s1 m).2 o⟩ (by simp [Pi.single_neg])).1]
  refine ⟨_, φ.toLinearMap ∘ₗ ρ, fun x y => show φ (ρ _) = φ (ρ x) * φ (ρ y) - φ (ρ y) * φ (ρ x) by rw [s2, map_sub, map_mul, map_mul], fun y z => ?_,
    fun x m μ e t c (u : c ∈ spectrum ℂ (φ (ρ x))) c' (u' : c' ∈ spectrum ℂ (φ (ρ x))) z v => ?_⟩
  · refine (LieSubmodule.mem_bot y).1 (((IsSimple.eq_bot_or_eq_top (R := ℂ) ⟨LinearMap.ker ρ, fun {u v} (t : ρ v = 0) =>
      (s2 u v).trans (by simp [t])⟩).resolve_right fun k => w.1 (funext fun i => ?_)).le (φ.map_eq_zero_iff.1 z))
    simpa using hWeightInduction Eq (fun _ => rfl) (fun j p q e => by
      rw [show ρ (b.e j) = 0 from k.ge (LieSubmodule.mem_top _)] at e; exact (zero_ne_one e).elim) 0 i .z
  have dg : (ρ x).IsDiag := by
    replace m : x ∈ Submodule.span ℂ (Set.range b.h) := (coe_lieSpan_eq_span_of_forall_lie_eq_zero (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact b.lie_h_h i j)).le (b.cartan_eq_lieSpan.le m)
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
    intro p q d
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, ← (b.sl2 j).lie_e_f, s2, (hRhoSpec j).2, (hRhoSpec j).1, Matrix.smul_apply, Matrix.sub_apply, mul_apply, mul_apply,
      Finset.sum_eq_zero fun t _ => ?_, Finset.sum_eq_zero fun t _ => ?_, sub_self, smul_zero]
    all_goals
      simp only [transpose_apply, of_apply]
      split_ifs with f g
      exacts [(d (Subtype.ext (by first | exact f.trans g.symm | exact add_right_cancel (f.symm.trans g)))).elim, mul_zero _,
        zero_mul _, zero_mul _]
  rw [AlgEquiv.spectrum_eq, ← dg.diagonal_diag, spectrum_diagonal] at u u'
  obtain ⟨p, rfl⟩ := u
  obtain ⟨q, rfl⟩ := u'
  have k : ∀ m, IsInvariantFamily b.A ϖ m → ∀ p : s, p.1 = m → ρ x p p + (m ⬝ᵥ μ : ℤ) = ρ x ⟨0, (s1 0).2 .z⟩ ⟨0, (s1 0).2 .z⟩ := fun m o => by
    induction o with
    | z => rintro ⟨_, _⟩ rfl; simp
    | s m i o ih =>
      refine fun p f => (hWeightInduction (fun m m' => ∀ p q : s, p.1 = m → q.1 = m' → ρ x p p + (m ⬝ᵥ μ : ℤ) = ρ x q q + (m' ⬝ᵥ μ : ℤ))
        (fun m p q f g => by rw [Subtype.ext (f.trans g.symm)]) (fun j p q f g => ?_) m i o p ⟨m, (s1 m).2 o⟩ f rfl).trans (ih _ rfl)
      have := congrFun₂ (s2 x (b.e j)) p q
      rw [e, map_zsmul, ← dg.diagonal_diag, Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, f, diag_apply,
        diag_apply, zsmul_one] at this
      constructor <;> rintro p' q' f' g' <;> rw [Subtype.ext f', Subtype.ext g', g, add_dotProduct, single_dotProduct] <;> push_cast
      exacts [by linear_combination -this, by linear_combination this]
  rw [show z = (q.1 - p.1) ⬝ᵥ μ from Int.cast_injective (α := ℂ) (by
    rw [sub_dotProduct, Int.cast_sub, ← v, diag_apply, diag_apply]
    linear_combination k _ ((s1 _).1 p.2) p rfl - k _ ((s1 _).1 q.2) q rfl)]
  exact t _ _ ((s1 _).1 q.2) ((s1 _).1 p.2)
end

variable {n r k : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} (P : RationalSlTwoFrame L J E A ⊤)
theorem spliceComm (cm : IsSpecialPoint E) (σ : IsIntegralAutomorph) (i : Fin r) : B L (S σ.symm (-I • permutationTags J)) (P.e i) = (P.μ σ i : ℂ) • P.e i ∧
    B L (S σ.symm (-I • permutationTags J)) (P.f i) = -(P.μ σ i : ℂ) • P.f i := by
  have : ∀ (v : Vec2 n ℂ) (m : ℤ), B L (permutationTags J) (S σ v) = (I * m) • S σ v → B L (S σ.symm (-I • permutationTags J)) v = (m : ℂ) • v := fun v m e => by
    rw [← galoisMap_symm_galoisMap σ v, ← galoisMap_bracket, map_smul, LinearMap.smul_apply, e, smul_smul, show -I * (I * m) = m by linear_combination -m * I_mul_I,
      galoisMap_smul, map_intCast]
  exact ⟨this _ _ (third_joint_of_generation_and_bounds P σ i), (this _ (-P.μ σ i) ((hDf2 P cm σ i).trans (by simp))).trans (by simp)⟩
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem weights_ab_of_rep (cm : IsSpecialPoint E) (ρ : Vec2 n ℂ →ₗ[ℂ] SquareMatrix k ℂ) (lie : ∀ x y, ⁅ρ x, ρ y⁆ = ρ (B L x y)) (ne : ∀ i, ρ (P.e i) ≠ 0) {σ : IsIntegralAutomorph}
    (u : P.μ σ ≠ 0) (e : ∀ σ, AuxiliaryBounds (ρ (S σ (-I • permutationTags J)))) : Ab A (Set.range P.μ) := by
  have t := degree_blockSum_ge P
  have hRhoRelations : IsTranslationBound A (fun i => ρ (P.e i)) fun i => ρ (P.f i) := ⟨fun i j => by rw [lie, lie, t.he, map_smul, Int.cast_smul_eq_zsmul],
    fun i j => by rw [lie, lie, t.basisThreePointLimit, map_smul, ← Int.cast_neg, Int.cast_smul_eq_zsmul], fun i j d => by rw [lie, t.hEq6 i j d, map_zero]⟩
  obtain ⟨l, hWeight, v, v0, q⟩ := hRhoRelations.wt (V := Fin k → ℂ) t.two ne ⟨0, P.isActiveSlot.2⟩ fun q =>
    ne _ (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  have hMuWeight : ∀ σ, ExplicitAbc A l (P.μ σ) := fun σ => by
    have a : ∀ i, ⁅(2 * I) • ρ (S σ.symm (-I • permutationTags J)), ρ (P.e i)⁆ = (P.μ σ i * (2 * I)) • ρ (P.e i) ∧
        ⁅(2 * I) • ρ (S σ.symm (-I • permutationTags J)), ρ (P.f i)⁆ = -(P.μ σ i * (2 * I)) • ρ (P.f i) := fun i => by
      rw [smul_lie, smul_lie, lie, lie, (spliceComm P cm σ i).1, (spliceComm P cm σ i).2, map_smul ρ, map_smul ρ]
      exact ⟨by module, by module⟩
    obtain ⟨c, w⟩ := HasShiftedWeightVector.z (A := A) (l := l) a v0 q
    have k : ∀ m, IsInvariantFamily A l m → c / (2 * I) - (m ⬝ᵥ P.μ σ : ℤ) ∈ spectrum ℂ (ρ (S σ.symm (-I • permutationTags J))) := fun m o => by
      obtain ⟨w, hWSpec, -, f⟩ : HasShiftedWeightVector (Fin k → ℂ) _ c A _ _ (P.μ σ) l m := by
        induction o with
        | z => exact w
        | s m i _ ih => exact ih.s hRhoRelations t.two ne a i
      have z : 2 * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
      refine mem_spectrum_iff_exists_eigenvector2.2 ⟨w, hWSpec, smul_right_injective _ z (((smul_mulVec _ _ _).symm.trans f).trans ?_)⟩
      beta_reduce
      rw [smul_smul, mul_sub, mul_div_cancel₀ _ z, mul_comm]
    exact fun m m' o o' => e _ _ (k m' o') _ (k m o) _ (by rw [sub_dotProduct, Int.cast_sub]; ring)
  exact ⟨l, ⟨hWeight, minuscule_of_explicit P.isActiveSlot.1 u (hMuWeight σ)⟩, Set.forall_mem_range.2 hMuWeight⟩

end PureShimura2.LT.A.K
