/- Reading edition
Bounds the number of root-element factors needed to write Weyl representatives and
integral group elements, relates coweight conjugation to ordered products, and assembles
these into an Iwahori-type factorization.
-/

import P.PureShimura.L.LeviDecompositionAndUniformizerCosets
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R] {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : SquareMatrix n R}

variable (H A) in
def HasBoundedRootWord (Q : Fin n → R → Prop) (N : ℕ) (g : SquareMatrix n R) : Prop := ∃ s : List (Fin n × R), s.length ≤ N ∧ (∀ p ∈ s, Q p.1 p.2) ∧
  ∃ t ∈ T H A, g = (s.map fun p => x H p.1 p.2).prod * t
variable {Q Q' : Fin n → R → Prop} {N N' : ℕ} {s : List (Fin n)}
theorem HasBoundedRootWord.mono (h : HasBoundedRootWord H A Q N g) (e : N ≤ N') (k : ∀ i a, Q i a → Q' i a) : HasBoundedRootWord H A Q' N' g :=
  let ⟨s, a, b, c⟩ := h; ⟨s, a.trans e, fun p q => k _ _ (b p q), c⟩
theorem HasBoundedRootWord.tor (h : g ∈ T H A) : HasBoundedRootWord H A Q 0 g := ⟨[], le_rfl, by simp, g, h, by simp⟩
theorem HasBoundedRootWord.F {a : Vec2 n R} (h : ∀ i ∈ s, Q i (a i)) : HasBoundedRootWord H A Q s.length (F H s a) :=
  ⟨s.map fun i => (i, a i), by simp, by simpa using h, 1, one_mem _, by rw [List.map_map, mul_one]; rfl⟩
theorem torus_mul_root_list_prod (u : Fin l → Rˣ) (s : List (Fin n × R)) : torusElement2 H u * (s.map fun p => x H p.1 p.2).prod =
    ((s.map fun p => (p.1, (selectCoordinateBlock u (H.wt p.1)).1 * p.2)).map fun p => x H p.1 p.2).prod * torusElement2 H u := by
  induction s with
  | nil => simp
  | cons p s ih => simp only [List.map_cons, List.prod_cons]; rw [← mul_assoc, torus_mul_root_elt, mul_assoc, ih, mul_assoc]
theorem HasBoundedRootWord.mul (k : ∀ i a, ∀ r ∈ A, Q i a → Q i (r * a)) (h : HasBoundedRootWord H A Q N g) (h' : HasBoundedRootWord H A Q N' g') : HasBoundedRootWord H A Q (N + N') (g * g') := by
  obtain ⟨s, a, b, t, c, rfl⟩ := h
  obtain ⟨s', a', b', t', c', rfl⟩ := h'
  obtain ⟨u, d, rfl⟩ := mem_torus_iff.1 c
  refine ⟨s ++ s'.map fun p => (p.1, (selectCoordinateBlock u (H.wt p.1)).1 * p.2), by simpa using add_le_add a a', fun p q => ?_, _, mul_mem c c', ?_⟩
  · rcases List.mem_append.1 q with q | q
    · exact b p q
    · obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
      exact k _ _ _ (selectCoordinateBlock_mem d _).1 (b' p r)
  · rw [List.map_append, List.prod_append, mul_assoc, ← mul_assoc (torusElement2 H u), torus_mul_root_list_prod, mul_assoc, mul_assoc]
variable (H A) in
def IsAdmissibleRoot (S : Set (Fin n)) (i : Fin n) (a : R) : Prop := H.wt i ≠ 0 ∧ i ∈ S ∧ a ∈ A
theorem rootData_mul_left {S} (i) (a : R) : ∀ r ∈ A, IsAdmissibleRoot H A S i a → IsAdmissibleRoot H A S i (r * a) := fun _ p q => ⟨q.1, q.2.1, mul_mem p q.2.2⟩
theorem HasBoundedRootWord.G (h : HasBoundedRootWord H A (IsAdmissibleRoot H A {i | H.wt i ∈ Λ}) N g) : g ∈ G H Λ A := by
  obtain ⟨s, -, b, t, c, rfl⟩ := h
  refine mul_mem (list_prod_mem fun _ q => ?_) (T_le_G c)
  obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
  exact rootElt_mem_G (b p r).1 (b p r).2.1 (b p r).2.2
theorem exists_list_nodup_mem_iff (Ψ : Set (Fin l → ℤ)) : ∃ s : List (Fin n), s.Nodup ∧ s.length ≤ n ∧ ∀ i, i ∈ s ↔ H.wt i ∈ Ψ := by
  classical
  exact ⟨(Finset.univ.filter fun i => H.wt i ∈ Ψ).toList, Finset.nodup_toList _,
    (Finset.nodup_toList _).length_le_card.trans_eq (Fintype.card_fin n), by simp⟩
theorem upper_eq_ordered_product (γ' : TaggedIndex H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ affineLineGrading Λ ν 0) (h : g ∈ Upper H Λ A ν) :
    ∃ a : Vec2 n R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧ g = F H s a := by
  obtain ⟨g, h0, rfl⟩ := (unipotent_map_subtype A γ'.two _).ge h
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ'.change_support_weight_bound (lattice_add_mem2 Λ) nd hs ((mem_upper_iff_homogeneous γ').1 h0)
  refine ⟨fun i => a i, fun i => (a i).2, fun i b => congrArg Subtype.val (a1 i b), ?_⟩
  show A.subtype.mapMatrix (F H s a) = _
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => mapMatrix_root _ γ'.two i _)
theorem HasBoundedRootWord.Upper (γ' : TaggedIndex H A) (h : g ∈ Upper H Λ A ν) (k : ∀ i, H.wt i ∈ affineLineGrading Λ ν 0 → ∀ a ∈ A, Q i a) : HasBoundedRootWord H A Q n g := by
  obtain ⟨s, nd, e, hs⟩ := exists_list_nodup_mem_iff (H := H) (affineLineGrading Λ ν 0)
  obtain ⟨a, a1, -, rfl⟩ := upper_eq_ordered_product γ' nd hs h
  exact (HasBoundedRootWord.F fun i b => k i ((hs i).1 b) _ (a1 i)).mono e fun _ _ => id
theorem exists_weyl_rep_bounded_word {ω : IntLatticeEnd l} (h : ω ∈ weylSubmonoid H Λ) : ∃ N, ∀ (R : Type) [CommRing R] (A : Subring R), AdmissibleRing H A →
    ∃ (g : SquareMatrix n R) (w : IntLatticeAut l), WittMultiIndex H w g ∧ (∀ v, w v = ω v) ∧ HasBoundedRootWord H A (IsAdmissibleRoot H A {i | H.wt i ∈ Λ}) N g := by
  unfold weylSubmonoid at h
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    refine ⟨3, fun R _ A γ => ?_⟩
    have hi : H.wt i ≠ 0 := wt_ne_zero_of_dotProduct_ne_zero (by rw [c.two]; omega)
    obtain ⟨m', _, c', u⟩ := γ.coordStepRel_spec i j hi c.of_equiv2
    obtain ⟨b, p, q⟩ := γ.exists_weyl_rep_sl2 c (by rwa [c.mEq, ← c'.mEq])
    refine ⟨_, _, q, fun _ => rfl, [(i, 1), (j, b), (i, 1)], le_rfl, ?_, 1, one_mem _, by simp [mul_assoc]⟩
    have r : IsAdmissibleRoot H A {i | H.wt i ∈ Λ} i 1 := ⟨hi, h, one_mem _⟩
    have r' : IsAdmissibleRoot H A {i | H.wt i ∈ Λ} j b := ⟨wt_ne_zero_of_add_eq_zero c.of_equiv2 hi, mem_of_add_eq_zero c.of_equiv2 h, p⟩
    simp [r, r']
  | one => exact ⟨0, fun R _ A _ => ⟨1, _, torus_weight_preserving (one_mem (T H A)), fun _ => rfl, .tor (one_mem _)⟩⟩
  | mul _ _ _ _ a b =>
    obtain ⟨N, a⟩ := a
    obtain ⟨N', b⟩ := b
    refine ⟨N + N', fun R _ A γ => ?_⟩
    obtain ⟨g, w, a1, a2, a3⟩ := a R A γ
    obtain ⟨g', w', b1, b2, hMulFactor⟩ := b R A γ
    exact ⟨_, _, a1.mul b1, fun v => by rw [AddEquiv.trans_apply, a2, b2]; rfl, a3.mul rootData_mul_left hMulFactor⟩
variable (H) in
theorem exists_bruhat_length_bound : ∃ N, ∀ (Λ : AuxVar2 l) (R : Type) [CommRing R] [Nontrivial R] (A : Subring R), AdmissibleRing H A → ∀ g ∈ weylRepresentativeSet H Λ A,
    HasBoundedRootWord H A (IsAdmissibleRoot H A {i | H.wt i ∈ Λ}) N g := by
  let P : Set (Fin n) × (Fin n → Fin n) → ℕ → Prop := fun p N => ∀ (R : Type) [CommRing R] (A : Subring R), AdmissibleRing H A →
    ∃ (g : SquareMatrix n R) (w : IntLatticeAut l), WittMultiIndex H w g ∧ (∀ j, H.wt (p.2 j) = w (H.wt j)) ∧ HasBoundedRootWord H A (IsAdmissibleRoot H A p.1) N g
  have : ∀ p, ∃ N, (∃ N, P p N) → P p N := fun p => (em (∃ N, P p N)).elim (fun ⟨N, h⟩ => ⟨N, fun _ => h⟩) fun h => ⟨0, fun z => (h z).elim⟩
  choose M hM using this
  obtain ⟨N, hN⟩ := Finite.exists_le M
  refine ⟨N, fun Λ R _ _ A γ' g ⟨a, w, b, ω, c, d⟩ => ?_⟩
  have γ := γ'.map A.subtype
  choose f hf using b.ex γ.toTaggedIndex a
  obtain ⟨hWeightSet, h1⟩ := exists_weyl_rep_bounded_word c
  obtain ⟨groupWitness, weightWitness, p, q, r⟩ := hM ({i | H.wt i ∈ Λ}, f) ⟨hWeightSet, fun R _ A γ => let ⟨g, w, p, q, r⟩ := h1 R A γ
    ⟨g, w, p, fun j => by rw [q, ← d]; exact (hf j).1, r⟩⟩ R A γ'
  obtain ⟨t, t1, rfl⟩ := γ.exists_torus_eq_mul_of_same_weyl γ'.two a r.G (fun s t z => b s t (by rwa [← (hf t).1, q])) p
  exact (r.mul rootData_mul_left (.tor t1)).mono (hN _) fun _ _ => id
theorem coweight_mul_ordered_product (ν) (ϖ : Rˣ) (s : List (Fin n)) (a : Vec2 n R) :
    H.scale2 ν ϖ * F H s a = F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) * H.scale2 ν ϖ := by
  induction s with
  | nil => simp [F]
  | cons i s ih => simp only [F, List.map_cons, List.prod_cons] at ih ⊢; rw [← mul_assoc, torusElt_mul_rootElt, mul_assoc, ih, mul_assoc]
theorem coeff_mem_of_product_mem (γ : TaggedIndex H R) (γ' : TaggedIndex H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ affineLineGrading Λ ν 0) {a : Vec2 n R} (h : ∀ i, i ∉ s → a i = 0)
    (e : ∀ i j, F H s a i j ∈ A) (i) : a i ∈ A := by
  have p := (γ.product_mem_and_invertible (lattice_add_mem2 Λ) (fun i => (hs i).1) a).1
  obtain ⟨b, b1, b2⟩ := upper_eq_ordered_product γ' nd hs (upper_mem_of_entries_mem γ γ' ((mem_upper_iff_homogeneous γ).2 p) e)
  rw [(γ.change_support_weight_bound (lattice_add_mem2 Λ) nd hs p).unique ⟨h, rfl⟩ b2]
  exact b1 i

theorem iwahori_factorization_of_common_extension (hundred_le_lam : boundedCommonFieldExtension) : IwahoriFactorization := fun n l H σ => by
  obtain ⟨c, hc⟩ := exists_factorial_threshold_local hundred_le_lam σ
  obtain ⟨N, hN⟩ := exists_bruhat_length_bound H
  refine ⟨c + N + 5 * n + 1, by omega, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.scaleParameter
  have γ := (γ'.map O.toSubring.subtype).toTaggedIndex
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → HasBoundedRootWord H O.toSubring (IsAdmissibleRoot H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, hTMem, v', hVPrimeMem, rfl⟩ := γ'.exists_bruhat_decomp_subring (b Λ) (ones_coweight_regular σ) (ones_coweight_regular σ) hg
    have p : ∀ {ν g}, g ∈ Upper H Λ O.toSubring ν → HasBoundedRootWord H O.toSubring (IsAdmissibleRoot H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .Upper γ'.toTaggedIndex h fun i p a q => ⟨ne_zero_of_mem_level p, p.1, q⟩
    exact ((p a1).mul rootData_mul_left (hN Λ K _ γ' s a2)).mul rootData_mul_left (((p a3).mul rootData_mul_left (.tor hTMem)).mul rootData_mul_left (p hVPrimeMem))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show HasBoundedRootWord H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have hQMulClosed : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.eq_of_mutual_pairing_two (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (G_entries_mem γ'.two h s t) r1
    rw [WeightedLieData.scale2, WeightedLieData.scale2, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      zpow_mem_iff_nonneg hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := tensorPow_mul_neg (H := H) ν ϖ
  have hDotNuZero : ∀ v ∈ hPrimeCase Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (mem_kernel_lattice_iff.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ affineLineGrading Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : SameCoset H Λ O.toSubring (m * (u' * H.scale2 ν ϖ)) (H.scale2 ν ϖ) :=
    ((sameCoset_mul_tensorPow hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, G_mono inf_le_left a2, commute_torusElt_of_orthogonal a2 hDotNuZero ϖ⟩
  obtain ⟨mulWitness, hWitnessMem, hMulEqOne2⟩ := ((h1.symm γ).mul (H.scale2 (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := exists_list_nodup_mem_iff (H := H) (affineLineGrading Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := upper_eq_ordered_product γ'.toTaggedIndex nd hs a1
  rw [coweight_mul_ordered_product, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at hMulEqOne2
  have hComparison := coeff_mem_of_product_mem γ γ'.toTaggedIndex nd hs (fun i q => by rw [p2 i q, mul_zero]) (hMulEqOne2 ▸ G_entries_mem γ'.two hWitnessMem)
  refine ((((HasBoundedRootWord.F fun i q => ⟨ne_zero_of_mem_level ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ hComparison i⟩).mono e fun _ _ => id).mul hQMulClosed
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (mem_kernel_lattice_iff.1 q.2.1).1, q.2.2, mul_mem (uniformizer_zpow_mem hϖ (by rw [hDotNuZero _ q.2.1]; omega)) q.2.2⟩)).mul hQMulClosed
    (.Upper γ'.toTaggedIndex a3 fun i p a q => ⟨ne_zero_of_mem_level p, p.1, q, mul_mem (uniformizer_zpow_mem hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id

end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
