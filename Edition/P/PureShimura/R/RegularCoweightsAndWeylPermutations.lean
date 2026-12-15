/- Reading edition
Studies regular coweights and chamber-crossing induction, characterizes upper unipotents
by weight support, and shows products of three root elements permute weight spaces
according to a lattice reflection.
-/

import P.PureShimura.T.TorusAndRootElementsOfChevalleyGroups
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R] {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : SquareMatrix n R}

variable (H Λ) in
def IsRegularCoweight (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ν ≠ 0
theorem IsRegularCoweight.neg2 (h : IsRegularCoweight H Λ ν) : IsRegularCoweight H Λ (-ν) := fun i a b => by rw [dotProduct_neg]; exact neg_ne_zero.2 (h i a b)
theorem dotProduct_one_pos {v : Fin l → ℤ} (h : 0 ≤ v) (h0 : v ≠ 0) : 0 < v ⬝ᵥ 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
  exact Finset.sum_pos' (fun k _ => by simpa using h k) ⟨k, Finset.mem_univ _, by simpa using lt_of_le_of_ne (h k) (Ne.symm hk)⟩
theorem ones_coweight_regular (σ : Std H) : IsRegularCoweight H Λ 1 := fun i a _ => (σ.base.2 i).elim (fun h => (dotProduct_one_pos h a).ne') fun h e => by
  have := dotProduct_one_pos (neg_nonneg.2 h) (neg_ne_zero.2 a)
  rw [neg_dotProduct, e] at this; omega
variable (H Λ) in
structure TransitionCoweights (i : Fin n) (ν weight17 ν' : Fin l → ℤ) : Prop where
  mem : H.wt i ∈ Λ
  pos : 0 < H.wt i ⬝ᵥ ν
  zero : H.wt i ⬝ᵥ weight17 = 0
  neg : H.wt i ⬝ᵥ ν' < 0
  hOtherIndices2 : ∀ a, a ≠ i → H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ weight17 ∧ 0 < H.wt a ⬝ᵥ ν'
theorem exists_power_series_correction (σ : Std H) (hν : IsRegularCoweight H Λ ν) (h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0) :
    ∃ i weight17 ν', H.wt i ⬝ᵥ μ < 0 ∧ TransitionCoweights H Λ i ν weight17 ν' := by
  obtain ⟨i, hi, hMinDotNu⟩ := Set.exists_min_image {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0} (fun i => H.wt i ⬝ᵥ ν) (Set.toFinite _) h
  obtain ⟨h1, h2, h3⟩ := hi
  obtain ⟨j, e⟩ := of_equiv2 σ i
  obtain ⟨_, ρ, c⟩ := σ.coordStepRel_spec (wt_ne_zero_of_dotProduct_ne_zero h2.ne') e
  refine ⟨i, (2 : ℤ) • ν - (H.wt i ⬝ᵥ ν) • ρ, (4 : ℤ) • ν - (2 * (H.wt i ⬝ᵥ ν) + 1) • ρ, h3, h1, h2, ?_, ?_, fun a a1 a2 a3 => ?_⟩ <;>
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  · rw [c.two]; omega
  · rw [c.two]; omega
  have b2 := (c.rowSchedule a).2
  by_cases k : 0 < H.wt a ⬝ᵥ ρ
  · obtain ⟨b, hb⟩ := dropUnit c k
    have e1 := H.inducedMap _ _ _ hb
    have hWtBNeZero : H.wt b ≠ 0 := fun z => a1 (H.one _ _ (by rw [e1, z, add_zero]) (wt_ne_zero_of_dotProduct_ne_zero a3.ne'))
    have b1 : H.wt b ∈ Λ := by simpa [e1] using sub_mem a2 h1
    obtain ⟨b', e'⟩ := of_equiv2 σ b
    have e2 : ∀ s, H.wt a ⬝ᵥ s = H.wt i ⬝ᵥ s + H.wt b ⬝ᵥ s := fun s => by rw [e1, add_dotProduct]
    have cartanForm_map_one := hν b hWtBNeZero b1
    have complement_mul_add := e2 ν
    have theta_structure_properties := e2 μ
    have hDotNu := dotProduct_neg_of_add_eq_zero e' ν
    have hDotMu := dotProduct_neg_of_add_eq_zero e' μ
    have hWtBDotNuPos : 0 < H.wt b ⬝ᵥ ν := by
      by_contra f
      by_cases f' : H.wt a ⬝ᵥ μ < 0
      · have : H.wt i ⬝ᵥ ν ≤ H.wt a ⬝ᵥ ν := hMinDotNu a ⟨a2, a3, f'⟩
        omega
      · have : H.wt i ⬝ᵥ ν ≤ H.wt b' ⬝ᵥ ν := hMinDotNu b' ⟨mem_of_add_eq_zero e' b1, by omega, by omega⟩
        omega
    have := mul_nonneg h2.le (sub_nonneg.2 b2)
    constructor <;> nlinarith
  · have := mul_nonneg h2.le (neg_nonneg.2 (not_lt.1 k))
    constructor <;> nlinarith
theorem TransitionCoweights.ne_and_pos_of_pos {weight17 ν'} (d : TransitionCoweights H Λ i ν weight17 ν') (σ : Std H) (hν : IsRegularCoweight H Λ ν) {a} (h : H.wt a ∈ Λ) (p : 0 < H.wt a ⬝ᵥ weight17) :
    a ≠ i ∧ 0 < H.wt a ⬝ᵥ ν := by
  obtain ⟨b, e⟩ := of_equiv2 σ a
  have q0 := hν a (wt_ne_zero_of_dotProduct_ne_zero p.ne') h
  have cartanForm_map_one := dotProduct_neg_of_add_eq_zero e weight17
  have complement_mul_add := d.hOtherIndices2 b (fun f => by rw [f, d.zero] at cartanForm_map_one; omega) (mem_of_add_eq_zero e h)
  rw [dotProduct_neg_of_add_eq_zero e, cartanForm_map_one] at complement_mul_add
  exact ⟨fun f => by rw [f, d.zero] at p; omega, by omega⟩
theorem regular_chamber_induction (σ : Std H) (hμ : IsRegularCoweight H Λ μ) {P : (Fin l → ℤ) → Prop}
    (st : ∀ i ν weight17 ν', IsRegularCoweight H Λ ν → IsRegularCoweight H Λ ν' → H.wt i ⬝ᵥ μ < 0 → TransitionCoweights H Λ i ν weight17 ν' → P ν' → P ν)
    (b : ∀ ν, (∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 < H.wt i ⬝ᵥ μ) → P ν) (hν : IsRegularCoweight H Λ ν) : P ν := by
  obtain ⟨N, hN⟩ : ∃ N, {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0}.ncard < N := ⟨_, Nat.lt_succ_self _⟩
  induction N generalizing ν with
  | zero => omega
  | succ N ih =>
    by_cases h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0
    · obtain ⟨i, weight17, ν', h3, d⟩ := exists_power_series_correction σ hν h
      have k1_2 : ∀ a, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (H.wt a ⬝ᵥ ν' < 0 → H.wt a ⬝ᵥ μ < 0) := fun a b c => by
        by_cases f : a = i
        · rw [f]; exact ⟨d.neg.ne, fun _ => h3⟩
        · have := d.hOtherIndices2 a f b c; omega
      have hNuPrimeSigns : ∀ a, H.wt a ≠ 0 → H.wt a ∈ Λ → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (0 < H.wt a ⬝ᵥ ν' → H.wt a ⬝ᵥ μ < 0 → 0 < H.wt a ⬝ᵥ ν) := fun a b c => by
        obtain ⟨a', e'⟩ := of_equiv2 σ a
        have q0 := hν a b c
        have cartanForm_map_one := k1_2 a c
        have complement_mul_add := k1_2 a' (mem_of_add_eq_zero e' c)
        rw [dotProduct_neg_of_add_eq_zero e', dotProduct_neg_of_add_eq_zero e', dotProduct_neg_of_add_eq_zero e'] at complement_mul_add
        omega
      have r : IsRegularCoweight H Λ ν' := fun a b c => (hNuPrimeSigns a b c).1
      refine st i ν weight17 ν' hν r h3 d (ih r (lt_of_lt_of_le (Set.ncard_lt_ncard ?_ (Set.toFinite _)) (Nat.le_of_lt_succ hN)))
      exact ⟨fun a c => ⟨c.1, (hNuPrimeSigns a (wt_ne_zero_of_dotProduct_ne_zero c.2.1.ne') c.1).2 c.2.1 c.2.2, c.2.2⟩, fun c => d.neg.not_gt (c ⟨d.mem, d.pos, h3⟩).2.1⟩
    · exact b ν fun i a c => lt_of_le_of_ne (not_lt.1 fun e => h ⟨i, a, c, e⟩) (hμ i (wt_ne_zero_of_dotProduct_ne_zero c.ne') a).symm
theorem lattice_add_mem2 (Λ : AuxVar2 l) : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem mem_upper_iff_homogeneous (γ : TaggedIndex H R) : g ∈ Upper H Λ ⊤ ν ↔ harm H.L g ∧ g - 1 ∈ TaggedSlotIndex H R (affineLineGrading Λ ν 0) :=
  ⟨fun h => (γ.unipotentRadical_eq_closure (lattice_add_mem2 Λ)).ge h, fun h => (γ.unipotentRadical_eq_closure (lattice_add_mem2 Λ)).le h⟩
theorem ordered_product_mem {S : Submonoid (SquareMatrix n R)} {s : List (Fin n)} {a : Vec2 n R} (h : ∀ i ∈ s, x H i (a i) ∈ S) : F H s a ∈ S :=
  list_prod_mem fun _ b => by obtain ⟨i, c, rfl⟩ := List.mem_map.1 b; exact h i c
theorem split (γ : TaggedIndex H R) (h1 : H.wt i ∈ Λ) (h2 : 0 < H.wt i ⬝ᵥ ν) (hg : g ∈ Upper H Λ ⊤ ν) :
    ∃ u ∈ U H ⊤ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν ∧ v ≠ H.wt i}, ∃ a, g = u * x H i a := by
  classical
  obtain ⟨s, nd, hs⟩ : ∃ s : List (Fin n), s.Nodup ∧ ∀ a, a ∈ s ↔ a ≠ i ∧ H.wt a ∈ affineLineGrading Λ ν 0 :=
    ⟨((Finset.univ.filter fun a => H.wt a ∈ affineLineGrading Λ ν 0).erase i).toList, Finset.nodup_toList _, by simp⟩
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.change_support_weight_bound (lattice_add_mem2 Λ) (s := s.concat i) (List.Nodup.concat (fun b => ((hs i).1 b).1 rfl) nd) (fun a => by
    rw [List.concat_eq_append, List.mem_append, List.mem_singleton, hs]
    by_cases f : a = i
    · exact iff_of_true (Or.inr f) (f ▸ ⟨h1, h2⟩)
    · simp [f]) ((mem_upper_iff_homogeneous γ).1 hg)
  refine ⟨F H s a, ordered_product_mem fun b c => ?_, a i, by simp [F]⟩
  obtain ⟨c1, c2⟩ := (hs b).1 c
  exact rootElt_mem_U (ne_zero_of_mem_level c2) ⟨c2.1, c2.2, fun f => c1 (H.one _ _ f (ne_zero_of_mem_level c2))⟩ trivial
section
variable (γ : TaggedIndex H R) (σ : Std H) {Z : Set (SquareMatrix n R)}
  (hDataZ : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (hμ : IsRegularCoweight H Λ μ)
include γ σ hDataZ hμ
theorem exists_upper_mul_comm (hν : IsRegularCoweight H Λ ν) (hg : g ∈ Upper H Λ ⊤ ν) {z} (hz : z ∈ Z) : ∃ u ∈ Upper H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z' := by
  refine regular_chamber_induction σ hμ (P := fun ν => ∀ g ∈ Upper H Λ ⊤ ν, ∀ z ∈ Z, ∃ u ∈ Upper H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z')
    (fun i ν weight17 ν' _ _ _ d ih g hg z hz => ?_) (fun ν h g hg z hz => ⟨g, mem_upper_of_unipotent hg fun i _ b => ⟨b.1, h i b.1 b.2⟩, z, hz, rfl⟩) hν g hg z hz
  obtain ⟨j, e⟩ := of_equiv2 σ i
  obtain ⟨v, hVSpec, a, rfl⟩ := split γ d.mem d.pos hg
  obtain ⟨b, z', hz', e1⟩ := hDataZ i j (wt_ne_zero_of_dotProduct_ne_zero d.pos.ne') d.mem e a z hz
  rw [mul_assoc, e1, ← mul_assoc]
  exact ih _ (mul_mem (mem_upper_of_unipotent hVSpec fun a _ c => ⟨c.1, (d.hOtherIndices2 a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).2⟩)
    (rootElt_mem_upper (mem_of_add_eq_zero e d.mem) (by have := d.neg; rw [dotProduct_neg_of_add_eq_zero e]; omega) trivial)) z' hz'
theorem exists_decomposition3 (h1 : 1 ∈ Z) (hT : ∀ u, ∀ z ∈ Z, torusElement2 H u * z ∈ Z) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ Upper H Λ ⊤ μ, ∃ z ∈ Z, g = u * z := by
  have := G_induction (P := fun g => ∀ u ∈ Upper H Λ ⊤ μ, ∀ z ∈ Z, ∃ u' ∈ Upper H Λ ⊤ μ, ∃ z' ∈ Z, g * (u * z) = u' * z')
    (fun t _ u a z b => ?_) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) hg 1 (one_mem _) 1 h1
  · simpa using this
  · obtain ⟨y, hYMem, y2⟩ := torus_mul_unipotent_eq (torusElement_mem_torus t) a
    exact ⟨y, hYMem, _, hT t z b, by rw [← mul_assoc, y2, mul_assoc]⟩
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (rootElt_mem_upper b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, hOneLeZ2, p2, hStep16⟩ := exists_upper_mul_comm γ σ hDataZ hμ.neg2 hμ d f
    rw [hStep16, ← mul_assoc]
    exact exists_upper_mul_comm γ σ hDataZ hμ hμ.neg2 (mul_mem (rootElt_mem_upper b (by have := hμ i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, hOneLeZ2, p2, hStep16⟩ := pb u d z f
    rw [mul_assoc, hStep16]
    exact pa u1 p1 hOneLeZ2 p2
end

abbrev IntLatticeAut (l : ℕ) := (Fin l → ℤ) ≃+ (Fin l → ℤ)
variable (H) in
def WittMultiIndex (w : IntLatticeAut l) (g : SquareMatrix n R) : Prop := ∀ a b, H.wt a ≠ w (H.wt b) → g a b = 0
variable (H R) in
def HasIntegralGrading (v : Fin l → ℤ) : SquareMatrix n R := diagonal fun a => if H.wt a = v then 1 else 0
variable {w w' : IntLatticeAut l}
theorem WittMultiIndex.blockProjectionMatrix (h : WittMultiIndex H w g) (v) : HasIntegralGrading H R (w v) * g = g * HasIntegralGrading H R v := Matrix.ext fun a b => by
  rw [HasIntegralGrading, HasIntegralGrading, diagonal_mul, mul_diagonal]
  by_cases f : H.wt a = w (H.wt b)
  · simp [f]
  · simp [h a b f]
theorem WittMultiIndex.inv2 (h : WittMultiIndex H w g) (e : g * g' = 1) : WittMultiIndex H w.symm g' := fun a b f => by
  have : g' * HasIntegralGrading H R (w (H.wt a)) = HasIntegralGrading H R (H.wt a) * g' := by
    rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc _ g, h.blockProjectionMatrix, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have := congrFun (congrFun this a) b
  rw [HasIntegralGrading, HasIntegralGrading, diagonal_mul, mul_diagonal, if_pos rfl, one_mul, if_neg fun z => f (by rw [z, w.symm_apply_apply]), mul_zero] at this
  exact this.symm
theorem WittMultiIndex.mul (h : WittMultiIndex H w g) (h' : WittMultiIndex H w' g') : WittMultiIndex H (w'.trans w) (g * g') := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases k : H.wt s = w' (H.wt b)
    · rw [h a s (by rwa [k]), zero_mul]
    · rw [h' s b k, mul_zero])
theorem weight_preserving_of_degree_zero (h : g ∈ TaggedSlotIndex H R {0}) : WittMultiIndex H (.refl _) g := fun a b f => h a b (sub_ne_zero.2 f)
theorem torus_weight_preserving (h : g ∈ T H A) : WittMultiIndex H (.refl _) g := by
  obtain ⟨u, -, rfl⟩ := mem_torus_iff.1 h
  exact weight_preserving_of_degree_zero (diagonal_mem (Set.mem_singleton _) _)
theorem WittMultiIndex.mul_mem_zeroBlock_of_symm (h : WittMultiIndex H w g) (h' : WittMultiIndex H w.symm g') : g' * g ∈ TaggedSlotIndex H R {0} := fun a b f =>
  h'.mul h a b fun z => f (by simpa [sub_eq_zero] using z)
theorem partitionEntropy (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem exists_ne_zero_of_mul_eq_one [Nontrivial R] (e : g * g' = 1) (j) : ∃ i, g i j ≠ 0 := by
  by_contra! f
  simpa [Matrix.mul_apply, f] using partitionEntropy (mul_eq_one_comm.1 e) j j
theorem WittMultiIndex.mapVector (h : WittMultiIndex H w g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a) (f : a ≠ i) : g a j = 0 :=
  h a j fun z => f (H.one _ _ (z.trans e.symm) (z ▸ (map_ne_zero_iff w w.injective).2 hj))
theorem WittMultiIndex.conj (h : WittMultiIndex H w g) (hm : harm H.L g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a : R) :
    g * x H j a = x H i (g i j * a) * g := mul_rootElt_of_mul_ad (by rw [hm, SecondAuxIndex.mapVector (h.mapVector hj e), ad_smul, smul_mul_assoc]) a
theorem WittMultiIndex.ex [Nontrivial R] (h : WittMultiIndex H w g) (γ : TaggedIndex H R) (hg : g ∈ G H Λ A) (j) : ∃ i, H.wt i = w (H.wt j) ∧ H.wt i - H.wt j ∈ Λ := by
  obtain ⟨g', -, e⟩ := G_le_units γ hg
  obtain ⟨i, hi⟩ := exists_ne_zero_of_mul_eq_one e j
  exact ⟨i, by_contra fun f => hi (h i j f), by_contra fun f => hi (mem_weightSpace_of_mem hg i j f)⟩
def reflection3 (v ν : Fin l → ℤ) (h : v ⬝ᵥ ν = 2) : IntLatticeAut l := AddEquiv.mk' (Function.Involutive.toPerm (fun s => s - (s ⬝ᵥ ν) • v) fun s => by
    simp only [sub_dotProduct, smul_dotProduct, h, smul_eq_mul]; module) fun s t => by
  show s + t - ((s + t) ⬝ᵥ ν) • v = s - (s ⬝ᵥ ν) • v + (t - (t ⬝ᵥ ν) • v)
  rw [add_dotProduct]; module
theorem reflection_apply {v : Fin l → ℤ} (h : v ⬝ᵥ ν = 2) (s) : reflection3 v ν h s = s - (s ⬝ᵥ ν) • v := rfl
theorem ad_bracket_eq_coroot_diagonal (c : LocalPowers H i j m ν) (two : IsUnit (2 : R)) {p : R} (hp : 2 * p = m) :
    ad H.L R (ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1) = diagonal fun a => ((H.wt a ⬝ᵥ ν : ℤ) : R) * p := by
  rw [ad_bracket_eq_commutator, coeff_operator_eigen_eq, coeff_operator_eigen_eq]
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun (congrFun c.monoElt s) t)
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, smul_eq_mul,
    diagonal_apply] at this
  refine two.mul_left_cancel ?_
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply]
  simp only [map_apply]
  push_cast at this
  rw [this, ← hp]
  split_ifs <;> ring
theorem small (γ : TaggedIndex H R) {k : ℤ} (h0 : k ≠ 0) (h1 : -4 ≤ k) (h2 : k ≤ 4) : IsUnit (k : R) := by
  have : IsUnit ((12 : ℤ) : R) := by
    convert (γ.two.mul γ.two).mul γ.three using 1; norm_num
  refine isUnit_of_dvd_unit (Int.cast_dvd_cast _ _ ?_) this
  interval_cases k <;> first | exact (h0 rfl).elim | norm_num
theorem weyl_elt_permutes_by_reflection (γ : TaggedIndex H R) (c : LocalPowers H i j m ν) {p a b : R} (hp : 2 * p = m) (e : p * a * b = -1) :
    WittMultiIndex H (reflection3 _ ν c.two) (x H i a * x H j b * x H i a) := by
  have hi : H.wt i ≠ 0 := wt_ne_zero_of_dotProduct_ne_zero (by rw [c.two]; omega)
  have hj := wt_ne_zero_of_add_eq_zero c.of_equiv2 hi
  have hWeightDotNu := dotProduct_neg_of_add_eq_zero c.of_equiv2 ν
  have m1 := AddSubgroup.mem_zmultiples (H.wt i)
  have hg : x H i a * x H j b * x H i a ∈ G H (.zmultiples (H.wt i)) ⊤ :=
    mul_mem (mul_mem (rootElt_mem_G hi m1 trivial) (rootElt_mem_G hj (mem_of_add_eq_zero c.of_equiv2 m1) trivial)) (rootElt_mem_G hi m1 trivial)
  have D := ad_bracket_eq_coroot_diagonal c γ.two hp
  have hh := Ring.mul_inverse_cancel _ γ.two
  have q : ∀ s, ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : R) * p) • (Pi.single s 1 : Vec2 n R)) := fun s => by
    rw [ad_mul_vec_antisymm, D, diagonal_mulVec_single2]
  have cartanForm_map_one := q i
  have complement_mul_add := q j
  have theta_structure_properties := ad_mul_vec_antisymm (L := H.L) (R := R) (Pi.single j 1) (Pi.single i 1)
  rw [hWeightDotNu] at complement_mul_add
  rw [c.two] at cartanForm_map_one complement_mul_add
  obtain ⟨h, hAdEq⟩ : ∃ h, ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = h := ⟨_, rfl⟩
  rw [hAdEq] at cartanForm_map_one complement_mul_add theta_structure_properties D
  have hXMulVec : ∀ s (a : R) v, x H s a *ᵥ v = v + a • ad H.L R (Pi.single s 1) *ᵥ v + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single s 1) *ᵥ v := fun s a v => by
    rw [x, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, pow_two (ad H.L R (Pi.single s 1)), mulVec_mulVec]
  have hXFixesBasis : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [hXMulVec, ad_single_mulVec_self]; simp
  have r1 : x H i a *ᵥ h = h - (2 * p * a) • (Pi.single i 1 : Vec2 n R) := by
    rw [hXMulVec, cartanForm_map_one, mulVec_neg, mulVec_smul, ad_single_mulVec_self]; push_cast; module
  have r2 : x H j b *ᵥ h = h + (2 * p * b) • (Pi.single j 1 : Vec2 n R) := by
    rw [hXMulVec, complement_mul_add, mulVec_neg, mulVec_smul, ad_single_mulVec_self]; push_cast; module
  have hXActionOnDiff : x H j b *ᵥ (h - (2 * p * a) • (Pi.single i 1 : Vec2 n R)) = -h - (2 * p * a) • (Pi.single i 1 : Vec2 n R) := by
    rw [mulVec_sub, mulVec_smul, r2, hXMulVec, theta_structure_properties, mulVec_neg, complement_mul_add]
    push_cast
    match_scalars <;> first | ring1 | linear_combination 2 * e | linear_combination (2 * p * b) * e + (2 * p ^ 2 * a * b ^ 2) * hh
  have hGammaAction := isHomogeneous_of_mem γ hg h
  rw [← mulVec_mulVec, ← mulVec_mulVec, r1, hXActionOnDiff, mulVec_sub, mulVec_neg, r1, mulVec_smul, hXFixesBasis, neg_sub, sub_sub_cancel_left, ad_neg, D] at hGammaAction
  intro s t f
  by_contra z
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (by_contra fun y => z (mem_weightSpace_of_mem hg s t y) : H.wt s - H.wt t ∈ AddSubgroup.zmultiples (H.wt i))
  have k1_2 := congrArg (· ⬝ᵥ ν) hk
  simp only [smul_dotProduct, sub_dotProduct, c.two, smul_eq_mul] at k1_2
  have b1 := c.rowSchedule s
  have b2 := c.rowSchedule t
  have hEntryEq := congrFun (congrFun hGammaAction s) t
  rw [neg_mul, Matrix.neg_apply, mul_diagonal, diagonal_mul] at hEntryEq
  refine z (((small γ (k := H.wt s ⬝ᵥ ν + H.wt t ⬝ᵥ ν) (fun y => f ?_) (by omega) (by omega)).mul
    (IsUnit.of_mul_eq_one (a := p) (-(a * b)) (by linear_combination -e))).mul_right_eq_zero.1 ?_)
  · rw [reflection_apply, show H.wt t ⬝ᵥ ν = -k by omega, neg_smul, hk]; abel
  · push_cast; linear_combination hEntryEq

end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
