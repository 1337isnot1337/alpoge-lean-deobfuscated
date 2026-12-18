/- Reading edition
Combines endomorphism lifts with an eightfold period decomposition to construct bounded
coordinate inclusions and compatible endomorphisms preserving the period lattice.
Names to read with care: `ratio_scalar_descends` involves no ratio or scalar. It descends
an endomorphism push to a period-linear map. `shearMatrix` is not a matrix. It extracts
lattice membership of one block. `exists_eight_block_splitting` constructs the eight section
maps and their bounds. It normalizes nothing.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.R.RationalPeriodMapsAndSplittings
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P
open CategoryTheory AlgebraicGeometry AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix

theorem RationalPeriodMaps.ratio_scalar_descends (endomorphism_push_properties : CanonicalHeights2.EndomorphismPushProperties) {K : Ground2} [NumberField K] {A : ArithmeticCore.AbelianHeights2.AbelianVariety2 K} {m : ℕ} {c : ImportedEmbedding A m} (s : EmbeddingPeriodData c) (f : endAlgebra A) (hf : IsMonHom f) :
    push f 0 = 0 ∧ ∃ a : RationalPeriodMap A.dim A.dim, IsPeriodLinear s.X.Ω s.X.Ω a ∧ ∀ b, push f (s.π b) = s.π (a b) := by
  have := s.binaryEquiv
  obtain ⟨add, -, -, N, hN⟩ := endomorphism_push_properties K A m c s f hf
  have z : push f 0 = 0 := left_eq_add.1 ((congrArg (push f) (add_zero 0)).symm.trans (add 0 0))
  have u : ∀ b, (remaining_condition s.X.Ω (withTensor b), s.π b) ∈ s.u := fun b => (s.emb.inducedMap.2 _ _).2 (s.hAnalytic2 b).symm
  obtain ⟨n, n0, hn⟩ := s.un.exists_model_with_given_periods.ker.2
  obtain ⟨a, ha⟩ := RationalPeriodMaps.embed2 s.emb.tr.sg N n0 fun b o x e => by
    have := hN _ _ (u (n • b))
    rw [hn b o, z, ← e] at this
    exact RationalPeriodMaps.exists_integral_coordinates_of_mem_lattice (s.emb.tr.ker.1 ((s.emb.inducedMap.1 x).1 ((s.emb.base.ker.1 _).1 this)))
  refine ⟨z, a, ⟨N, ha⟩, fun b => sub_eq_zero.1 (s.emb.base.ker.2 _ ?_)⟩
  have := sub_mem (hN _ _ (u b)) (u (a b))
  rwa [Prod.mk_sub_mk, ha, sub_self] at this

theorem RationalPeriodMaps.shearMatrix {g : ℕ} {L : AddSubgroup (RatCharSpace (Fin g))} {φ : Fin 8 → RationalPeriodMap (8 * g) g} (h : ArithmeticCore.AbelianHeights2.Dual.IsIntegralBlockSplit L φ) {b : RatCharSpace (Fin (8 * g))} {a : RatCharSpace (Fin g)}
    (k : ∀ q, φ q b = (Pi.single 4 a : Fin 8 → RatCharSpace (Fin g)) q) (m : b ∈ intLattice _) : a ∈ L := by
  obtain ⟨t, ht⟩ := h
  have := ((ht b).1 m 0).2
  have z : ∀ j : Fin 4, φ (j.castAdd 4) b = 0 := fun j => (k _).trans (Pi.single_eq_of_ne (M := fun _ : Fin 8 => RatCharSpace (Fin g)) (i := 4) (i' := j.castAdd 4) (Fin.ne_of_val_ne j.2.ne) a)
  have w : φ (Fin.natAdd 4 (0 : Fin 4)) b = a := (k 4).trans (by rw [Pi.single_eq_same])
  simpa only [z, w, smul_zero, Finset.sum_const_zero, sub_zero] using this
theorem RationalPeriodMaps.exists_eight_block_splitting {g h : ℕ} {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : CellAssignment Ω) (o' : CellAssignment W) {φ : Fin 8 → RationalPeriodMap h g} {l : ℕ}
    (iso : EquivariantBasisChanges W Ω φ l) (on : ∀ x : Fin 8 → RatCharSpace (Fin g), ∃ a, ∀ i, φ i a = x i) {π : RatCharSpace (Fin g) →+ G} (low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ intLattice (Fin h))
    (up : ∀ a ∈ intLattice (Fin h), ∀ i, π (l • φ i a) = 0) : ∃ ψ : Fin 8 → RationalPeriodMap g h, (∀ i k a, φ k (ψ i a) = (Pi.single i a : Fin 8 → RatCharSpace (Fin g)) k) ∧
      (∀ i, (IsPeriodLinear Ω W (ψ i) ∧ ∀ a, π a = 0 → ψ i a ∈ intLattice (Fin h)) ∧ IsIsogenyBounded Ω W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧ (∀ C y, IsIsogenyBounded W W C y → IsIsogenyBounded Ω W C (y ∘ₗ ψ 4)) ∧
      ∀ i (a : RationalPeriodMap g g), IsPeriodLinear Ω Ω a → (∀ b, π b = 0 → π (a b) = 0) → ∃ y : RationalPeriodMap h h, IsPeriodLinear W W y ∧ (∀ b ∈ intLattice (Fin h), y b ∈ intLattice (Fin h)) ∧ y ∘ₗ ψ 4 = l • (ψ i ∘ₗ a) := by
  obtain ⟨ψ, k, hPsi, li⟩ := RationalPeriodMaps.inv2 o o' iso on
  have la : ∀ i a, π a = 0 → ψ i a ∈ intLattice (Fin h) := fun i a z => low _ fun q => by
    rw [k]
    obtain rfl | n := eq_or_ne q i
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne n, map_zero]
  refine ⟨ψ, k, fun i => ⟨⟨(li i).1, la i⟩, ?_⟩, hPsi, fun C y => RationalPeriodMaps.bound_comp_symplectic_period_map o o' (li 4).1 (li 4).2, fun i a p e =>
    ⟨ψ i ∘ₗ a ∘ₗ (l • φ 4), RationalPeriodMaps.period_map_comp_scaled_triple o o' l (li i).1 p (iso.lin 4), fun b q => la i (a (l • φ 4 b)) (e _ (up b q 4)), LinearMap.ext fun b => ?_⟩⟩
  · have := RationalPeriodMaps.bound_comp_symplectic_period_map o o' (li i).1 (li i).2 (RationalPeriodMaps.one2 o')
    rwa [LinearMap.id_comp] at this
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, k, Pi.single_eq_same, map_nsmul]

theorem eight_block_decomp_of_endomorphism_push (endomorphism_push_properties : CanonicalHeights2.EndomorphismPushProperties) : CanonicalHeights2.EightBlockHomDecomposition := by
  intro K _ A m c s
  have := s.binaryEquiv
  obtain ⟨ψ, k, h1, h2, h3, h4⟩ := RationalPeriodMaps.exists_eight_block_splitting s.emb.tr.sg s.un.sg s.un.iso s.un.jet_block_map_eq_top s.un.low s.un.up
  refine ⟨ψ, h1, h2, fun a q => AddMonoidHom.mem_ker.1 (RationalPeriodMaps.shearMatrix s.shearMatrix (fun r => k 4 r a) q), h3, fun f i hf => ?_⟩
  obtain ⟨z, a, l, e⟩ := RationalPeriodMaps.ratio_scalar_descends endomorphism_push_properties s f hf
  obtain ⟨y, hy⟩ := h4 i a l fun b q => (e b).symm.trans ((congrArg (push f) q).trans z)
  exact ⟨a, y, l, e, hy⟩
end CanonicalHeights2.P
