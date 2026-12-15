/- Reading edition
Proves evaluation lemmas for Witt families, weighted homogeneity and degree bounds for
cleared polynomials, and Lagrange interpolation annihilation, combined to establish a
root-level assembly statement.
-/

module
public import P.AbelianHeights.C.ConeWittPresentationReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Witt

variable {p : ℕ} [Fact p.Prime] {σ A B : Type} [CommRing A] [CommRing B]

private theorem coeff_zero_aeval (y : CoordinateFamily p σ A) (G : MvPolynomial σ ℤ) :
    (aeval y G).coeff 0 = aeval (fun l => (y l).coeff 0) G := by
  have := DFunLike.congr_fun
    (comp_aeval y (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this

private theorem aeval_map_wittFamily (f : A →+* B) (y : CoordinateFamily p σ A) (G : MvPolynomial σ ℤ) :
    aeval (CoordinateFamily.map f y) G = WittVector.map f (aeval y G) := by
  have := DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) f).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this.symm

private theorem ev_map_algHom2 {k : Type} [Field k] [Algebra k A] [Algebra k B] {dep : σ → ℕ}
    (f : A →ₐ[k] B) (y : CoordinateFamily p σ A) (Q : CoordPolynomial k dep) :
    ev k dep (CoordinateFamily.map (f : A →+* B) y) Q = f (ev k dep y Q) := by
  have := DFunLike.congr_fun (comp_aeval (fun v : CoordIndex dep => (y v.1.1).coeff v.1.2) f) Q
  simpa [ev, CoordinateFamily.map, WittVector.map_coeff] using this.symm

private theorem coeff_zero_pow_mul_of_unit {t : WittVector p A} (ht : t.coeff 0 = 1) (n : ℕ)
    (w : WittVector p A) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

private theorem isPoint_map5 {𝒞 : Cone} {y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) A} (hy : 𝒞.IsPoint2 y)
    (f : A →+* B) : 𝒞.IsPoint2 (CoordinateFamily.map f y) := by
  obtain ⟨hI, α, hα⟩ := hy
  refine ⟨fun G hG => by rw [aeval_map_wittFamily, hI G hG, map_zero], α, ?_⟩
  rw [aeval_map_wittFamily, WittVector.map_coeff]
  exact hα.map f

end Witt

section MainLemmas2

variable {σ ι R M : Type} [CommSemiring R]

private theorem isWeightedHomogeneous_rename [AddCommMonoid M] {τ : Type} {w : σ → M}
    {w' : τ → M} {e : σ → τ} (he : ∀ i, w' (e i) = w i) {G : MvPolynomial σ R} {m : M}
    (hG : G.IsWeightedHomogeneous w m) : (rename e G).IsWeightedHomogeneous w' m := by
  rw [G.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [he]

private theorem isWeightedHomogeneous_aeval_zero [AddCommMonoid M] {w : σ → M}
    {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w 0) (F : Polynomial R) :
    (Polynomial.aeval φ F).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isWeightedHomogeneous_C w (F.coeff i)).mul (hφ.pow i)

private theorem totalDegree_aeval_le (φ : MvPolynomial σ R) (F : Polynomial R) :
    (Polynomial.aeval φ F).totalDegree ≤ F.natDegree * φ.totalDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_pow _ _).trans ?_)
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem weightedTotalDegree_sum_mul_le {w : σ → ℕ} (s : Finset ι)
    (E T : ι → MvPolynomial σ R) {N : ℕ} (hE : ∀ i ∈ s, (E i).IsWeightedHomogeneous w 0)
    (hT : ∀ i ∈ s, (T i).weightedTotalDegree w ≤ N) :
    (∑ i ∈ s, E i * T i).weightedTotalDegree w ≤ N := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨i, hi, hd⟩ := Finset.mem_biUnion.mp (support_sum hd)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [map_add, hE i hi (mem_support_iff.mp ha), zero_add]
  exact (le_weightedTotalDegree w hb).trans (hT i hi)

end MainLemmas2

private theorem lagrange_basis_annihilates {k A : Type} [Field k] [DecidableEq k] [CommRing A]
    [Algebra k A] {s : Finset k} {ω : k} (hω : ω ∈ s) {r : A}
    (hr : Polynomial.aeval r (Lagrange.nodal s id) = 0) :
    Polynomial.aeval r (Lagrange.basis s id ω) * (r - algebraMap k A ω) = 0 := by
  have h : Lagrange.basis s id ω * (Polynomial.X - Polynomial.C ω) =
      Polynomial.C (Lagrange.nodalWeight s id ω) * Lagrange.nodal s id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hω, ← Lagrange.nodal_erase_eq_nodal_div hω,
      Lagrange.nodal_eq_mul_nodal_erase hω, id]
    ring
  simpa [hr] using congrArg (Polynomial.aeval r) h

section Cone

variable (𝒞 : Cone) {k : Type} [Field k] (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)

private def zerothWittCoord3 (l : 𝒞.θ ⊕ 𝒞.η) : CoordIndex 𝒞.depth :=
  ⟨(l, 0), by cases l <;> simp [Cone.depth]⟩

private def wittRootPolynomial (k : Type) [Field k] : CoordPolynomial k 𝒞.depth :=
  rename (zerothWittCoord3 𝒞) (map (Int.castRingHom k) root)

variable {𝒞 root}

private theorem eval_wittRootPolynomial {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra k A]
    (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) A) :
    ev k 𝒞.depth y (wittRootPolynomial 𝒞 root k) = aeval (fun l => (y l).coeff 0) root := by
  rw [wittRootPolynomial, ev, aeval_rename, ← algebraMap_int_eq, aeval_map_algebraMap]
  rfl

private theorem cleared_isWeightedHomogeneous
    (hRootHomog2 : root.IsWeightedHomogeneous 𝒞.lossWeight 0) (p : ℕ) :
    (wittRootPolynomial 𝒞 root k).IsWeightedHomogeneous
      (fun v => 𝒞.lossWeight v.1.1 * p ^ v.1.2) 0 :=
  isWeightedHomogeneous_rename (fun l => by simp [zerothWittCoord3])
    fun d hd => hRootHomog2 fun h => hd (by rw [coeff_map, h, map_zero])

private theorem cleared_isWeightedHomogeneous_level :
    (wittRootPolynomial 𝒞 root k).IsWeightedHomogeneous (fun v => v.1.2) 0 :=
  isWeightedHomogeneous_rename (w := fun _ => 0) (fun l => by simp [zerothWittCoord3])
    fun d _ => by simp [Finsupp.weight_apply]

private theorem totalDegree_cleared_le :
    (wittRootPolynomial 𝒞 root k).totalDegree ≤ root.totalDegree :=
  (totalDegree_rename_le _ _).trans (Finset.sup_mono (support_map_subset _ _))

private theorem aeval_eq_zero_of_root_value {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.rootIdeal root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.rootIdeal root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

private theorem aeval_root_of_ideal_vanishing {q : Polynomial ℤ} (hIdealMem9 : Polynomial.aeval root q ∈ 𝒞.I)
    {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) A)
    (hy : ∀ G ∈ 𝒞.I, aeval y G = 0) :
    Polynomial.aeval (aeval (fun l => (y l).coeff 0) root) q = 0 := by
  have h := Polynomial.aeval_algHom_apply
    (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom (aeval y root) q
  rw [Polynomial.aeval_algHom_apply (aeval y) root q, hy _ hIdealMem9, map_zero] at h
  rw [← coeff_zero_aeval]
  exact h

end Cone

theorem root_level_assembly : nonvanishingImpliesRegularCenters := by
  classical
  intro hCriterion 𝒞 g e b hg ⟨root, q, p₀, hRootHomog2, hq, hIdealMem9, hA⟩ d
  obtain ⟨c, hc⟩ := hCriterion 𝒞
  refine ⟨max p₀ (b + c + q.natDegree * root.totalDegree), fun p _ hp => ?_⟩
  obtain ⟨hsep, hDisc⟩ := hA p ((le_max_left _ _).trans_lt hp)
  have hbc : b + c + q.natDegree * root.totalDegree < p := (le_max_right _ _).trans_lt hp
  intro x hx
  have hQMapNeZero : q.map (Int.castRingHom (PrimeFieldClosure p)) ≠ 0 := (hq.map _).ne_zero
  set s := (q.map (Int.castRingHom (PrimeFieldClosure p))).roots.toFinset with hs
  have hNodalEq : Lagrange.nodal s id = q.map (Int.castRingHom (PrimeFieldClosure p)) := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, hs, Multiset.toFinset_val,
      (Polynomial.nodup_roots hsep).dedup]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map _)
      IsAlgClosed.card_roots_eq_natDegree
  have hmem : ∀ z : PrimeFieldClosure p, z ∈ s ↔ Polynomial.aeval z q = 0 := by
    intro z
    rw [hs, Multiset.mem_toFinset, Polynomial.mem_roots hQMapNeZero, Polynomial.IsRoot.def,
      ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]
    exact Iff.rfl
  have hcard : s.card ≤ q.natDegree := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (hq.natDegree_map _).le)
  have hRootProp : ∀ ω : s, 𝒞.hasWittNonvanishingFamily p (𝒞.rootIdeal root (ω : PrimeFieldClosure p)) g (p * e + b) c := by
    intro ω
    obtain ⟨𝒮, 𝒜, hρ, hdim, hw⟩ := hDisc ω ((hmem ω).mp ω.2)
    rw [← hdim]
    exact hc p (PrimeFieldClosure p) _ 𝒮 𝒜 _ hρ (hdim ▸ hg) hw
  choose P hPdeg hPRoot2 hPSpec21 using fun ω : s =>
    hRootProp ω {j // aeval (fun l => (x j l).coeff 0) root = (ω : PrimeFieldClosure p)} (fun j => x j.1)
      (fun j => hx j.1) fun j =>
        aeval_eq_zero_of_root_value (j.2.trans (Algebra.algebraMap_self_apply _).symm)
  refine ⟨fun f => ∑ ω : s,
    Polynomial.aeval (wittRootPolynomial 𝒞 root (PrimeFieldClosure p)) (Lagrange.basis s id ω) * P ω f,
    fun f => ⟨?_, ?_, ?_⟩, fun j => ?_, fun A _ _ y hy => ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun ω _ => ?_
    simpa using (isWeightedHomogeneous_aeval_zero (cleared_isWeightedHomogeneous hRootHomog2 p)
      _).mul (hPdeg ω f).1
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ω _ => ?_)
    have h1 := (totalDegree_aeval_le (wittRootPolynomial 𝒞 root (PrimeFieldClosure p))
      (Lagrange.basis s id ω)).trans
      (Nat.mul_le_mul ((Lagrange.natDegree_basis (Set.injOn_id _) ω.2).le.trans
        ((Nat.sub_le _ _).trans hcard)) totalDegree_cleared_le)
    have h2 := (hPdeg ω f).2.1
    refine (totalDegree_mul _ _).trans ?_
    rw [mul_add, mul_one]
    linarith
  · exact weightedTotalDegree_sum_mul_le _ _ _
      (fun ω _ => isWeightedHomogeneous_aeval_zero cleared_isWeightedHomogeneous_level _)
      fun ω _ => (hPdeg ω f).2.2
  · set r := aeval (fun l => (x j l).coeff 0) root
    have hj : r ∈ s := (hmem _).mpr (aeval_root_of_ideal_vanishing hIdealMem9 (x j) (hx j).1)
    obtain ⟨f, hf⟩ := hPRoot2 ⟨r, hj⟩ ⟨j, rfl⟩
    refine ⟨f, ?_⟩
    have hEvBasis : ∀ ω : s, ev _ _ (x j)
        (Polynomial.aeval (wittRootPolynomial 𝒞 root (PrimeFieldClosure p)) (Lagrange.basis s id ω)) =
        (Lagrange.basis s id ω).eval r := fun ω => by
      rw [← Polynomial.aeval_algHom_apply, eval_wittRootPolynomial]
      exact congrFun (Polynomial.coe_aeval_eq_eval _) _
    rw [map_sum, Finset.sum_eq_single ⟨r, hj⟩ ?_ (by simp)]
    · have h1 : (Lagrange.basis s id (⟨r, hj⟩ : s)).eval r = 1 :=
        Lagrange.eval_basis_self (Set.injOn_id _) hj
      rw [map_mul, hEvBasis, h1, one_mul]
      exact hf
    · intro ω _ hω
      have h0 : (Lagrange.basis s id ω).eval r = 0 :=
        Lagrange.eval_basis_of_ne (v := id) (j := r) (Subtype.coe_injective.ne hω) hj
      rw [map_mul, hEvBasis, h0, zero_mul]
  set r := aeval (fun l => (y l).coeff 0) root with hrDef
  have hr : Polynomial.aeval r (Lagrange.nodal s id) = 0 := by
    rw [hNodalEq, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    exact aeval_root_of_ideal_vanishing hIdealMem9 y hy.1
  have hCoeffDetermines : ∀ y' : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) A,
      (fun l => (y' l).coeff 0) = (fun l => (y l).coeff 0) → ∀ f,
      ev (PrimeFieldClosure p) _ y' (∑ ω : s,
        Polynomial.aeval (wittRootPolynomial 𝒞 root (PrimeFieldClosure p)) (Lagrange.basis s id ω) * P ω f) =
      ∑ ω : s, Polynomial.aeval r (Lagrange.basis s id ω) * ev (PrimeFieldClosure p) _ y' (P ω f) := by
    intro y' hy' f
    simp only [map_sum, map_mul, ← Polynomial.aeval_algHom_apply, eval_wittRootPolynomial, hy',
      ← hrDef]
  have hQuotZero : ∀ ω : s, ∀ a : A, Ideal.Quotient.mk (Ideal.span {r - algebraMap (PrimeFieldClosure p) A ω}) a = 0 →
      Polynomial.aeval r (Lagrange.basis s id ω) * a = 0 := by
    intro ω a ha
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    rw [mul_left_comm, lagrange_basis_annihilates ω.2 hr, mul_zero]
  have hquot : ∀ ω : s,
      (∀ f f', Ideal.Quotient.mk (Ideal.span {r - algebraMap (PrimeFieldClosure p) A ω})
        ((aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (PrimeFieldClosure p) _ y (P ω f) -
          (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (PrimeFieldClosure p) _ y (P ω f')) = 0) ∧
      ∀ f (t : WittVector p A), t.coeff 0 = 1 →
        Ideal.Quotient.mk (Ideal.span {r - algebraMap (PrimeFieldClosure p) A ω})
          (ev (PrimeFieldClosure p) _ (fun l => t ^ 𝒞.lossWeight l * y l) (P ω f) - ev (PrimeFieldClosure p) _ y (P ω f)) = 0 := by
    intro ω
    set I := Ideal.span {r - algebraMap (PrimeFieldClosure p) A ω}
    set π := Ideal.Quotient.mkₐ (PrimeFieldClosure p) I
    have hCoeffZero : ∀ G ∈ 𝒞.rootIdeal root (ω : PrimeFieldClosure p),
        aeval (fun l => (CoordinateFamily.map (π : A →+* A ⧸ I) y l).coeff 0) G = 0 := by
      refine aeval_eq_zero_of_root_value ?_
      rw [← coeff_zero_aeval, aeval_map_wittFamily, WittVector.map_coeff, coeff_zero_aeval, ← hrDef,
        ← π.commutes]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
    obtain ⟨h1, h2⟩ := hPSpec21 ω _ (CoordinateFamily.map (π : A →+* A ⧸ I) y) (isPoint_map5 hy _) hCoeffZero
    refine ⟨fun f f' => ?_, fun f t ht => ?_⟩
    · have := h1 f f'
      rw [aeval_map_wittFamily, aeval_map_wittFamily, WittVector.map_coeff, WittVector.map_coeff, ev_map_algHom2,
        ev_map_algHom2] at this
      rw [← Ideal.Quotient.mkₐ_eq_mk (PrimeFieldClosure p), map_sub, map_mul, map_mul, map_pow, map_pow]
      exact sub_eq_zero.mpr this
    · have := h2 f (WittVector.map (π : A →+* A ⧸ I) t) (by rw [WittVector.map_coeff, ht, map_one])
      have hScaledCoeff : (fun l => WittVector.map (π : A →+* A ⧸ I) t ^ 𝒞.lossWeight l *
          CoordinateFamily.map (π : A →+* A ⧸ I) y l) =
          CoordinateFamily.map (π : A →+* A ⧸ I) (fun l => t ^ 𝒞.lossWeight l * y l) := by
        funext l
        simp [CoordinateFamily.map]
      rw [hScaledCoeff, ev_map_algHom2, ev_map_algHom2] at this
      rw [← Ideal.Quotient.mkₐ_eq_mk (PrimeFieldClosure p), map_sub]
      exact sub_eq_zero.mpr this
  refine ⟨fun f f' => ?_, fun f t ht => ?_⟩
  · rw [hCoeffDetermines y rfl, hCoeffDetermines y rfl, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    linear_combination hQuotZero ω _ ((hquot ω).1 f f')
  · have hCoeffEq : (fun l => (t ^ 𝒞.lossWeight l * y l).coeff 0) = fun l => (y l).coeff 0 :=
      funext fun l => coeff_zero_pow_mul_of_unit ht _ _
    rw [hCoeffDetermines _ hCoeffEq, hCoeffDetermines y rfl]
    refine Finset.sum_congr rfl fun ω _ => ?_
    linear_combination hQuotZero ω _ ((hquot ω).2 f t ht)

end ArithmeticCore.AbelianHeights2.SlotRelation
