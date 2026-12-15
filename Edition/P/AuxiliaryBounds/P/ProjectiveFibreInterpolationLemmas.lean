/- Reading edition
Proves that fibre interpolation over finite sets of projective points is Lipschitz,
dominates summed Gram pairings and preserves orthogonality, and expresses squared
distances of weighted basis values as L² integrals.
-/

module

public import P.AuxiliaryBounds.L.LogWindowEnergyDecomposition

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (IsAdmissibleForm CoordDual IsBoxCone projectiveLimit supportFiberLimit_congr support_fiber_add_smul)
export _root_.AuxiliaryTheory.PrimeCoordinates (support_fiber_cancels_on_steps dist_supportFiberLimit_le sum_gram_le_supportFiberLimit prime_field_embedding_left_inverse embed2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Pigeonhole2
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)}

private theorem prime_field_embedding_left_inverse (u : OnePoint (ZMod p)) : Function.invFun (embed2 p : OnePoint (ZMod p) ↪ OnePoint (PrimeFieldClosure p)) (embed2 p u) = u :=
  Function.leftInverse_invFun (embed2 p).injective u

private theorem inv_fun_prime_field_embedding_apply2 (v : OnePoint (ZMod p)) : Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 p v) = v :=
  Function.leftInverse_invFun (embed2 p).injective v

section HelperLemmas

variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

private theorem cancels_on_steps_of_mem_mapped_set {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.Orthogonal2 n n' (z v)) :
    ∀ v ∈ C.map (embed2 p), Filtration2.CancelsOnSteps n n' (z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) := by
  intro v hWitness
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hWitness
  rw [inv_fun_prime_field_embedding_apply2]
  exact (Filtration2.IsOpposite.compatible_iff_params_ok hn).2 (hk u hu)

theorem projective_op_congr (h : ∀ v ∈ C, z v = z' v) : fibreInterp p C z s = fibreInterp p C z' s := by
  unfold fibreInterp
  exact supportFiberLimit_congr _ _ _ _ _ fun v hWitness => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hWitness; rw [prime_field_embedding_left_inverse]; exact h u hu

theorem dist_fibre_interp_le_sum_dist : dist (fibreInterp p C z s) (fibreInterp p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  unfold fibreInterp
  refine (dist_supportFiberLimit_le _ _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, prime_field_embedding_left_inverse]

theorem sum_gram_le_gram_fibre_interp2 (u : M.F) : ∑ v ∈ C, pairing2 (z v) u ≤ pairing2 (fibreInterp p C z s) u := by
  unfold fibreInterp
  refine le_of_eq_of_le ?_ (sum_gram_le_supportFiberLimit _ _ _ _ u)
  simp only [Finset.sum_map, prime_field_embedding_left_inverse]

theorem orthogonal_fibre_interp {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.Orthogonal2 n n' (z v)) :
    MetricCone.Orthogonal2 n n' (fibreInterp p C z s) := by
  unfold fibreInterp
  refine (Filtration2.IsOpposite.compatible_iff_params_ok hn).1 (support_fiber_cancels_on_steps _ _ _ _ hn fun v hWitness => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hWitness
  rw [prime_field_embedding_left_inverse]; exact (Filtration2.IsOpposite.compatible_iff_params_ok hn).2 (hk u hu)

theorem fibre_interp_box_const_smul {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.Orthogonal2 n n' (z v)) (c : ℝ≥0) :
    fibreInterp p C (fun v => z v ⊞₂ c • n) s = fibreInterp p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  unfold fibreInterp
  have := support_fiber_add_smul p _ (fun v => z (Function.invFun (embed2 p) v)) (embed2 p s) hn (fun v hWitness => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hWitness
    rw [prime_field_embedding_left_inverse]; exact (Filtration2.IsOpposite.compatible_iff_params_ok hn).2 (hk u hu)) (fun _ => c)
  simpa [Finset.sum_const, Finset.card_map, nsmul_eq_mul] using this

end HelperLemmas

structure OrthogonalOppositePairs (n₀ n₀' n₁ n₁' : M.F) : Prop where
  firstOpposite : n₀ ⊞₂ n₀' = 0
  second_opposite : n₁ ⊞₂ n₁' = 0
  keep : MetricCone.Orthogonal2 n₀ n₀' n₁

def OrthogonalToBoth (n₀ n₀' n₁ n₁' x : M.F) : Prop := MetricCone.Orthogonal2 n₀ n₀' x ∧ MetricCone.Orthogonal2 n₁ n₁' x

namespace OrthogonalOppositePairs

variable {n₀ n₀' n₁ n₁' x y : M.F} (T : OrthogonalOppositePairs n₀ n₀' n₁ n₁')

include T

private theorem orthogonal_box_smul_second (hx : MetricCone.Orthogonal2 n₀ n₀' x) (c : ℝ≥0) : MetricCone.Orthogonal2 n₀ n₀' (x ⊞₂ c • n₁) :=
  Orthogonal2.box T.firstOpposite hx (T.keep.smul c)

theorem orthogonal_to_both_box (hx : OrthogonalToBoth n₀ n₀' n₁ n₁' x) (hy : OrthogonalToBoth n₀ n₀' n₁ n₁' y) : OrthogonalToBoth n₀ n₀' n₁ n₁' (x ⊞₂ y) := by
  exact ⟨Orthogonal2.box T.firstOpposite hx.1 hy.1, Orthogonal2.box T.second_opposite hx.2 hy.2⟩

theorem orthogonal_to_both_fibre_interp {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, OrthogonalToBoth n₀ n₀' n₁ n₁' (z v)) (s) : OrthogonalToBoth n₀ n₀' n₁ n₁' (fibreInterp p C z s) := by
  exact ⟨orthogonal_fibre_interp C s T.firstOpposite fun v hWitness => (hz v hWitness).1, orthogonal_fibre_interp C s T.second_opposite fun v hWitness => (hz v hWitness).2⟩

theorem shift (hx : MetricCone.Orthogonal2 n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [smul_box, box_comm (c • n₀), (Orthogonal2.box_assoc2 (smul_box_eq_zero T.firstOpposite c) (hx.smul_left2 c) ((T.keep.smul c).smul_left2 c)).symm]

theorem box_assoc2 (hx : OrthogonalToBoth n₀ n₀' n₁ n₁' x) (hy : OrthogonalToBoth n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (Orthogonal2.box T.firstOpposite hx.1 hy.1), T.shift hy.1, Orthogonal2.box_assoc2 (smul_box_eq_zero T.second_opposite c) (hx.2.smul_left2 c)
    (hy.2.smul_left2 c), Orthogonal2.box_assoc2 (smul_box_eq_zero T.firstOpposite c) (hx.1.smul_left2 c)
    ((Orthogonal2.box T.firstOpposite hy.1 (T.keep.smul c)).smul_left2 c)]

theorem dist_box_eq_of_compatible (hx : OrthogonalToBoth n₀ n₀' n₁ n₁' x) (hy : OrthogonalToBoth n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1, Orthogonal2.dist_box_eq_of_compatible (smul_box_eq_zero T.firstOpposite c) ((Orthogonal2.box T.firstOpposite hx.1 (T.keep.smul c)).smul_left2 c)
    ((Orthogonal2.box T.firstOpposite hy.1 (T.keep.smul c)).smul_left2 c), Orthogonal2.dist_box_eq_of_compatible (smul_box_eq_zero T.second_opposite c) (hx.2.smul_left2 c)
    (hy.2.smul_left2 c)]

theorem box_translation_interchange (hx : OrthogonalToBoth n₀ n₀' n₁ n₁' x) (hy : OrthogonalToBoth n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (Orthogonal2.box T.firstOpposite hx.1 hy.1), box_comm (c • n₀) x, box_comm (c • n₁) y, box_comm (x ⊞₂ c • n₀),
    ← Orthogonal2.box_assoc2 (smul_box_eq_zero T.firstOpposite c) ((Orthogonal2.box T.firstOpposite hy.1 (T.keep.smul c)).smul_left2 c) (hx.1.smul_left2 c),
    box_comm (y ⊞₂ c • n₁) x, ← Orthogonal2.box_assoc2 (smul_box_eq_zero T.second_opposite c) (hx.2.smul_left2 c) (hy.2.smul_left2 c)]

theorem vectorJet_gram_V_and_orthogonal (hx : MetricCone.Orthogonal2 n₀ n₀' x) : pairing2 x (n₀ ⊞₂ n₁) = pairing2 x n₀ + pairing2 x n₁ := by
  rw [box_comm, Orthogonal2.inner_box_left_of_compatible T.firstOpposite T.keep hx, add_comm]

theorem fibre_interp_box_smul_pair {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, OrthogonalToBoth n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    fibreInterp p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = fibreInterp p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [projective_op_congr (z' := fun v => z v ⊞₂ c • n₁ ⊞₂ c • n₀) C s fun v hWitness => T.shift (hz v hWitness).1 c]
  have h1 := fibre_interp_box_const_smul (z := fun v => z v ⊞₂ c • n₁) C s T.firstOpposite
    (fun v hWitness => Orthogonal2.box T.firstOpposite (hz v hWitness).1 (T.keep.smul c)) c
  have h2 := fibre_interp_box_const_smul (z := z) C s T.second_opposite (fun v hWitness => (hz v hWitness).2) c
  rw [h1, h2, ← T.shift (T.orthogonal_to_both_fibre_interp hz s).1]

end OrthogonalOppositePairs

theorem gram_fibre_interp_eq_zero {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, pairing2 (z v) n = 0 ∧ pairing2 (z v) n' = 0) (s) : pairing2 (fibreInterp p C z s) n = 0 := by
  have h1 := sum_gram_le_gram_fibre_interp2 C s n (z := z)
  have h2 := sum_gram_le_gram_fibre_interp2 C s n' (z := z)
  rw [Finset.sum_eq_zero fun v hWitness => (h v hWitness).1] at h1
  rw [Finset.sum_eq_zero fun v hWitness => (h v hWitness).2] at h2
  have h3 := orthogonal_fibre_interp C s hn fun v hWitness => (by simp [MetricCone.Orthogonal2, (h v hWitness).1, (h v hWitness).2] : MetricCone.Orthogonal2 n n' (z v))
  unfold MetricCone.Orthogonal2 at h3; linarith

theorem admissible_zero : isAdmissibleWeight p 0 := by
  exact isAdmissibleWeight.const 0

theorem integrable_mul_comp {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨-, C, hC⟩ := h.mul h'
  refine Integrable.of_bound (h.1.coe_nnreal_real.mul h'.1.coe_nnreal_real).aestronglyMeasurable C ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with μ hμ
  have : (γ * γ') μ ≤ C := hC ⟨μ, by simpa using hμ, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact_mod_cast this

private theorem exists_admissible_dual_pair {d d' : CoordSpace p} (hd : LinearIndependent (ZMod p) ![d, d']) :
    ∃ φ : Fin 2 → CoordDual p, (∀ α, IsAdmissibleForm p (φ α)) ∧ ∀ α β, φ α (![d, d'] β) = if α = β then 1 else 0 := by
  classical
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (d.support ∪ d'.support)
  let π : CoordSpace p →ₗ[ZMod p] CoordSpace p :=
    { toFun := Finsupp.filter (· < N), map_add' := fun _ _ => Finsupp.filter_add,
      map_smul' := fun _ _ => Finsupp.filter_smul }
  have hπ : ∀ β, π (![d, d'] β) = ![d, d'] β := fun β => (Finsupp.filter_eq_self_iff _ _).2 fun n hn =>
    Finset.mem_range.1 (hN (by fin_cases β <;> simp_all))
  let b := Module.Basis.span hd
  choose g hg using fun α => LinearMap.exists_extend (b.coord α)
  have hWitness : ∀ α β, g α (![d, d'] β) = if α = β then 1 else 0 := fun α β => by
    have h := LinearMap.congr_fun (hg α) (b β)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at h
    rw [h]; simp [b, Finsupp.single_apply, eq_comm]
  refine ⟨fun α => g α ∘ₗ π, fun α => ⟨fun h0 => ?_, ?_⟩, fun α β => by simp [hπ, hWitness]⟩
  · simpa [hπ, hWitness] using LinearMap.congr_fun h0 (![d, d'] α)
  · filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h0 : Finsupp.filter (· < N) (e p n) = 0 := by
      ext m; simp only [e, Finsupp.filter_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> first | rfl | omega
    show g α (π (e p n)) = 0
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, h0, map_zero]

section TransportedFamily

variable (B : TransportedFamily p M) {d d' : CoordSpace p} {a b a' b' : ℝ → ℝ≥0}

theorem embed_base_eq_zero (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.F_smul_weight admissible_zero 0 hd

private theorem tangent_realization_admissible_weight_image (hd : d ≠ 0) : IsBoxCone {x | ∃ a, isAdmissibleWeight p a ∧ B.F a d = x} := by
  refine ⟨⟨0, admissible_zero, embed_base_eq_zero B hd⟩, ?_, ?_⟩
  · rintro c _ ⟨a, ha, rfl⟩
    exact ⟨c • a, ha.smul c, B.F_smul_weight ha c hd⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, ha.add hb, B.F_add_weight ha hb hd⟩

theorem dist_sq_eq_integral_sq_sub (ha : isAdmissibleWeight p a) (ha' : isAdmissibleWeight p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i : ∀ {g g' : ℝ → ℝ≥0}, isAdmissibleWeight p g → isAdmissibleWeight p g' → Integrable (fun μ => (g μ * g' μ : ℝ)) B.m :=
    fun hg hg' => integrable_mul_comp B.measure_compl_support_eq_zero hg hg'
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, ← MetricCone.inner_self, ← MetricCone.inner_self, B.gram_F_F_same ha ha hd, B.gram_F_F_same ha' ha' hd, B.gram_F_F_same ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul, ← integral_sub]
  · congr 1; ext μ; ring
  · exact (i ha ha).add (i ha' ha')
  · exact (i ha ha').const_mul 2

theorem dist_sq_box_eq_sum_of_linear_independent (hd : LinearIndependent (ZMod p) ![d, d']) (ha : isAdmissibleWeight p a) (hb : isAdmissibleWeight p b)
    (ha' : isAdmissibleWeight p a') (hb' : isAdmissibleWeight p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 := by
  obtain ⟨φ, hφ, hPhiAux⟩ := exists_admissible_dual_pair hd
  obtain ⟨K, hK, hm, -⟩ := B.exists_common_cancellation_set ![d, d'] φ hφ hPhiAux
  have L : ∀ {x y z : M.F}, x ∈ K → y ∈ K → z ∈ K → pairing2 (x ⊞₂ y) z = pairing2 x z + pairing2 y z := @fun x y z hx hy hz => by
    rw [inner_comm, hK.add _ hx _ hy _ hz, inner_comm z x, inner_comm z y]
  have R : ∀ {x y z}, x ∈ K → y ∈ K → z ∈ K → pairing2 z (x ⊞₂ y) = pairing2 z x + pairing2 z y := fun hx hy hz => hK.add _ hx _ hy _ hz
  have hx := (hm a 0 ha).1; have hy := (hm b 1 hb).1; have hx' := (hm a' 0 ha').1; have hy' := (hm b' 1 hb').1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy hx' hy'
  have e1 := R hx hy (hK.box _ hx _ hy); have e2 := R hx' hy' (hK.box _ hx' _ hy')
  have hRelXY := R hx' hy' (hK.box _ hx _ hy)
  rw [L hx hy hx, L hx hy hy] at e1; rw [L hx' hy' hx', L hx' hy' hy'] at e2; rw [L hx hy hx', L hx hy hy'] at hRelXY
  simp only [MetricCone.dist_sq_eq_norm_sq_sub_inner, ← MetricCone.inner_self]
  rw [e1, e2, hRelXY]
  linarith [B.gram_F_F_indep ha hb hd, B.gram_F_F_indep ha hb' hd, B.gram_F_F_indep ha' hb hd, B.gram_F_F_indep ha' hb' hd, inner_comm (B.F b d') (B.F a d),
    inner_comm (B.F b' d') (B.F a' d), inner_comm (B.F b d') (B.F a' d), inner_comm (B.F a' d) (B.F a d), inner_comm (B.F b' d') (B.F b d')]

end TransportedFamily

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Pigeonhole2
