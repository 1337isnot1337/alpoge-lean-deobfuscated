import EffectiveRoth.WittSetup
import RationalAbc.Certificates.Construction
import RationalAbc.LocalEstimate.TranslationWeights

/-!
# Hasse derivative shift on Witt approximation ideals

Reading edition of project 11, `P.M75506` (lines 13–28, 78–83) and `P.M22246` (lines 10–314).
Defines `linearWittForm` and `approximationIdeal`, and proves that applying a Witt Hasse
derivative of normalized weight at most `c` shifts `approximationIdeal` from level `ν` to `ν - c`.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace EffectiveRothReading

-- Project 11 · P.M22246 · lines 14–18
section ApproximationIdeal

variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
  {f : WittVector p (WittCoordinatePolynomial K dep)}

omit [Fact p.Prime] in
private theorem indexWeight_single_one (v : WittCoordIdx dep) :
    indexWeight p 1 (Finsupp.single v 1) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 := by
  rw [indexWeight_single, Nat.cast_one, one_mul, Pi.one_apply, one_mul, coordWeight]

-- Project 11 · P.M22246 · lines 19–59
private theorem one_mem_approximationIdeal {t : ℝ} (ht : t ≤ 0) :
    (1 : WittCoordinatePolynomial K dep) ∈ approximationIdeal p K dep n f t := by
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨1, ?_, by simp⟩)
  rw [mem_weightAtLeast_iff]
  intro a ha
  have h0 : a = 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 ha)
      (by simp [MvPolynomial.coeff_one, Ne.symm h])
  subst h0
  simpa [indexWeight] using ht

private theorem mem_approximationIdeal_of_nonpos {t : ℝ} (ht : t ≤ 0)
    (Q : WittCoordinatePolynomial K dep) :
    Q ∈ approximationIdeal p K dep n f t := by
  simpa using (approximationIdeal p K dep n f t).mul_mem_left Q (one_mem_approximationIdeal ht)

private theorem approximationIdeal_anti {s t : ℝ} (h : s ≤ t) :
    approximationIdeal p K dep n f t ≤ approximationIdeal p K dep n f s := by
  unfold approximationIdeal
  refine Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ => ?_))
  rw [mem_weightAtLeast_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ a ha)

private theorem mul_le_approximationIdeal (s t : ℝ) :
    approximationIdeal p K dep n f s * approximationIdeal p K dep n f t ≤
      approximationIdeal p K dep n f (s + t) := by
  unfold approximationIdeal
  rw [Ideal.span_mul_span]
  refine Ideal.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨A * B, mul_mem_weightAtLeast hA hB, by simp⟩

private theorem coeff_mem_approximationIdeal {j : ℕ} (hj : j < n) :
    f.coeff j ∈ approximationIdeal p K dep n f ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  refine Ideal.subset_span (Submodule.mem_map.2
    ⟨(X (⟨((), j), hj⟩ : WittCoordIdx (fun _ : Unit => n)) :
        WittCoordinatePolynomial K (fun _ : Unit => n)), ?_,
      by rw [AlgHom.toLinearMap_apply]; exact evalWitt_X _ _⟩)
  rw [mem_weightAtLeast_iff]
  intro a ha
  erw [support_X, Finset.mem_singleton] at ha
  subst ha
  exact (indexWeight_single_one (p := p) (dep := fun _ : Unit => n)
    (⟨((), j), hj⟩ : WittCoordIdx (fun _ : Unit => n))).ge

-- Project 11 · P.M22246 · lines 60–120
variable (p K dep n f) in
private def coeffBoundSubgroup (t : ℝ) :
    AddSubgroup (WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep) where
  carrier := {G | ∀ J : WittMultiIndex dep,
    G.coeff J ∈ approximationIdeal p K dep n f (t - indexWeight p 1 J)}
  zero_mem' := by
    intro J
    rw [show (0 : WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep).coeff J = 0 from
      map_zero (lcoeff (WittCoordinatePolynomial K dep) J)]
    exact zero_mem _
  add_mem' := by
    intro G H hG hH J
    rw [show (G + H).coeff J = G.coeff J + H.coeff J from
      map_add (lcoeff (WittCoordinatePolynomial K dep) J) G H]
    exact add_mem (hG J) (hH J)
  neg_mem' := by
    intro G hG J
    rw [show (-G).coeff J = -G.coeff J from
      map_neg (lcoeff (WittCoordinatePolynomial K dep) J) G]
    exact neg_mem (hG J)

private theorem mem_coeffBoundSubgroup {t : ℝ}
    {G : WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep} :
    G ∈ coeffBoundSubgroup p K dep n f t ↔
      ∀ J : WittMultiIndex dep, G.coeff J ∈ approximationIdeal p K dep n f (t - indexWeight p 1 J) :=
  Iff.rfl

private theorem mem_coeffBoundSubgroup_of_nonpos {t : ℝ} (ht : t ≤ 0)
    (G : WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep) :
    G ∈ coeffBoundSubgroup p K dep n f t :=
  mem_coeffBoundSubgroup.2 fun J =>
    mem_approximationIdeal_of_nonpos
      (by linarith [indexWeight_nonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) J]) _

private theorem coeffBoundSubgroup_anti {s t : ℝ} (h : s ≤ t) :
    coeffBoundSubgroup p K dep n f t ≤ coeffBoundSubgroup p K dep n f s :=
  fun _ hG => mem_coeffBoundSubgroup.2 fun J =>
    approximationIdeal_anti (by linarith) (mem_coeffBoundSubgroup.1 hG J)

private theorem mul_mem_coeffBoundSubgroup {s t : ℝ}
    {G H : WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep}
    (hG : G ∈ coeffBoundSubgroup p K dep n f s)
    (hH : H ∈ coeffBoundSubgroup p K dep n f t) :
    G * H ∈ coeffBoundSubgroup p K dep n f (s + t) := by
  classical
  rw [mem_coeffBoundSubgroup]
  intro J
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxsum : x.1 + x.2 = J := by simpa using hx
  have hd : s + t - indexWeight p 1 J =
      (s - indexWeight p 1 x.1) + (t - indexWeight p 1 x.2) := by
    rw [← hxsum, indexWeight_add]
    ring
  rw [hd]
  exact mul_le_approximationIdeal _ _
    (Ideal.mul_mem_mul (mem_coeffBoundSubgroup.1 hG x.1) (mem_coeffBoundSubgroup.1 hH x.2))

private theorem pow_mem_coeffBoundSubgroup {t : ℝ}
    {G : WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep}
    (hG : G ∈ coeffBoundSubgroup p K dep n f t) (k : ℕ) :
    G ^ k ∈ coeffBoundSubgroup p K dep n f (k * t) := by
  induction k with
  | zero => exact mem_coeffBoundSubgroup_of_nonpos (by simp) _
  | succ k ih =>
    rw [pow_succ]
    have h := mul_mem_coeffBoundSubgroup ih hG
    rwa [show ((k + 1 : ℕ) : ℝ) * t = k * t + t by push_cast; ring]

private theorem prod_mem_coeffBoundSubgroup {σ : Type} (s : Finset σ)
    (g : σ → WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep) (t : σ → ℝ)
    (h : ∀ i ∈ s, g i ∈ coeffBoundSubgroup p K dep n f (t i)) :
    ∏ i ∈ s, g i ∈ coeffBoundSubgroup p K dep n f (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact mem_coeffBoundSubgroup_of_nonpos (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_coeffBoundSubgroup (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end ApproximationIdeal

-- Project 11 · P.M22246 · lines 123–288
section Linear

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {α β : WittVector p (PrimeFieldClosure p)}

variable (p n α β) in
private def linearWittFiltration :
    Filtration (WittCoordinatePolynomial
      (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) (constantDepth 2 n)) where
  F x := coeffBoundSubgroup p (PrimeFieldClosure p) (constantDepth 2 n) n
    (linearWittForm p n α β) (-(x : ℝ) * p / (p : ℝ) ^ n)
  one := mem_coeffBoundSubgroup_of_nonpos (by simp) _
  mul := by
    intro x y a b ha hb
    have h := mul_mem_coeffBoundSubgroup ha hb
    have e : -((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n =
        -(x : ℝ) * p / (p : ℝ) ^ n + -(y : ℝ) * p / (p : ℝ) ^ n := by
      push_cast
      ring
    change a * b ∈ coeffBoundSubgroup p (PrimeFieldClosure p) (constantDepth 2 n) n
      (linearWittForm p n α β) (-((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n)
    rw [e]
    exact h

private theorem linearWittFiltration_neg_pow (j : ℕ) :
    (linearWittFiltration p n α β).F (-1 * (p : ℤ) ^ j) =
      coeffBoundSubgroup p (PrimeFieldClosure p) (constantDepth 2 n) n
        (linearWittForm p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  change coeffBoundSubgroup p (PrimeFieldClosure p) (constantDepth 2 n) n
    (linearWittForm p n α β) (-((-1 * (p : ℤ) ^ j : ℤ) : ℝ) * p / (p : ℝ) ^ n) = _
  congr 1
  push_cast
  ring

private theorem degreeBound_zero_all (m : ℕ)
    (a : WittVector p (WittCoordinatePolynomial
      (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) (constantDepth 2 n))) :
    DegreeBound (linearWittFiltration p n α β) 0 m a :=
  fun _ _ => mem_coeffBoundSubgroup_of_nonpos (by simp) _

private theorem degreeBound_wittVariables (m : ℕ) (l : Fin 2) :
    DegreeBound (linearWittFiltration p n α β) (-1) m
      (wittVariables p (constantDepth 2 n)
        (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) l) := by
  intro j _
  rw [linearWittFiltration_neg_pow]
  by_cases hj : j < n
  · rw [Coord.coeff_lt_depth (show j < constantDepth 2 n l from hj), mem_coeffBoundSubgroup]
    intro J
    rw [coeff_X]
    split_ifs with hJ
    · subst hJ
      exact one_mem_approximationIdeal (sub_nonpos.2
        (indexWeight_single_one (p := p) (dep := constantDepth 2 n)
          (Coord.index l j hj)).ge)
    · exact zero_mem _
  · have hc : (wittVariables p (constantDepth 2 n)
        (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) l).coeff j = 0 := by
      simp [wittVariables, constantDepth, hj]
    rw [hc]
    exact zero_mem _

private theorem degreeBound_map_C_linearWittForm {m : ℕ} (hm : m < n) :
    DegreeBound (linearWittFiltration p n α β) (-1) m
      (WittVector.map (C : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →+*
          WittCoordinatePolynomial
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
            (constantDepth 2 n))
        (linearWittForm p n α β)) := by
  intro j hj
  rw [linearWittFiltration_neg_pow, WittVector.map_coeff, mem_coeffBoundSubgroup]
  intro J
  rw [coeff_C]
  split_ifs with hJ
  · subst hJ
    rw [show indexWeight p 1 (0 : WittMultiIndex (constantDepth 2 n)) = 0 by
        simp [indexWeight],
      sub_zero]
    exact coeff_mem_approximationIdeal (hj.trans_lt hm)
  · exact zero_mem _

private theorem expandAtSum_coeff_mem_coeffBoundSubgroup {j : ℕ} (hj : j < n) :
    expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p)
        ((linearWittForm p n α β).coeff j) ∈
      coeffBoundSubgroup p (PrimeFieldClosure p) (constantDepth 2 n) n
        (linearWittForm p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hα : ∀ γ : WittVector p (PrimeFieldClosure p),
      WittVector.map (expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p) :
          WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →+*
          WittCoordinatePolynomial
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
            (constantDepth 2 n))
        (WittVector.map (algebraMap (PrimeFieldClosure p)
          (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))) γ) =
      WittVector.map (algebraMap (PrimeFieldClosure p)
        (WittCoordinatePolynomial
          (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
          (constantDepth 2 n))) γ := by
    intro γ
    ext1 i
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, RingHom.coe_coe,
      AlgHom.commutes]
  have hα' : ∀ γ : WittVector p (PrimeFieldClosure p),
      WittVector.map (C :
          WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →+*
          WittCoordinatePolynomial
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
            (constantDepth 2 n))
        (WittVector.map (algebraMap (PrimeFieldClosure p)
          (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))) γ) =
      WittVector.map (algebraMap (PrimeFieldClosure p)
        (WittCoordinatePolynomial
          (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
          (constantDepth 2 n))) γ := by
    intro γ
    ext1 i
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      ← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply (PrimeFieldClosure p)
        (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
        (WittCoordinatePolynomial
          (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
          (constantDepth 2 n))]
  have ht : ∀ l : Fin 2, WittVector.truncate n
      (WittVector.map (expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p) :
          WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →+*
          WittCoordinatePolynomial
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
            (constantDepth 2 n))
        (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) l)) =
      WittVector.truncate n
        (WittVector.map (C :
            WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →+*
            WittCoordinatePolynomial
              (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
              (constantDepth 2 n))
          (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) l) +
          wittVariables p (constantDepth 2 n)
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) l) :=
    fun l => truncate_eval_variables (K := PrimeFieldClosure p) (dep := constantDepth 2 n)
      (mapFamily (C :
          WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →+*
          WittCoordinatePolynomial
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
            (constantDepth 2 n))
        (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p)) +
        wittVariables p (constantDepth 2 n)
          (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))) l
  have key : WittVector.truncate n
      (WittVector.map (expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p) :
          WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →+*
          WittCoordinatePolynomial
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
            (constantDepth 2 n))
        (linearWittForm p n α β)) =
      WittVector.truncate n
        (WittVector.map (C :
            WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →+*
            WittCoordinatePolynomial
              (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
              (constantDepth 2 n))
          (linearWittForm p n α β) +
          (WittVector.map (algebraMap (PrimeFieldClosure p)
              (WittCoordinatePolynomial
                (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
                (constantDepth 2 n))) α *
            wittVariables p (constantDepth 2 n)
              (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) 0 +
          WittVector.map (algebraMap (PrimeFieldClosure p)
              (WittCoordinatePolynomial
                (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
                (constantDepth 2 n))) β *
            wittVariables p (constantDepth 2 n)
              (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) 1)) := by
    simp only [linearWittForm, map_add, map_mul, hα, hα', ht]
    ring
  have hc : expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p)
        ((linearWittForm p n α β).coeff j) =
      (WittVector.map (C :
          WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →+*
          WittCoordinatePolynomial
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
            (constantDepth 2 n))
        (linearWittForm p n α β) +
        (WittVector.map (algebraMap (PrimeFieldClosure p)
            (WittCoordinatePolynomial
              (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
              (constantDepth 2 n))) α *
          wittVariables p (constantDepth 2 n)
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) 0 +
        WittVector.map (algebraMap (PrimeFieldClosure p)
            (WittCoordinatePolynomial
              (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
              (constantDepth 2 n))) β *
          wittVariables p (constantDepth 2 n)
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) 1)).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) key
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h
  have hI : DegreeBound (linearWittFiltration p n α β) (-1) j
      (WittVector.map (C :
          WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →+*
          WittCoordinatePolynomial
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
            (constantDepth 2 n))
        (linearWittForm p n α β) +
        (WittVector.map (algebraMap (PrimeFieldClosure p)
            (WittCoordinatePolynomial
              (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
              (constantDepth 2 n))) α *
          wittVariables p (constantDepth 2 n)
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) 0 +
        WittVector.map (algebraMap (PrimeFieldClosure p)
            (WittCoordinatePolynomial
              (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
              (constantDepth 2 n))) β *
          wittVariables p (constantDepth 2 n)
            (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) 1)) :=
    (degreeBound_map_C_linearWittForm hj).add
      ((((degreeBound_zero_all j _).mul (degreeBound_wittVariables j 0)).add
        ((degreeBound_zero_all j _).mul (degreeBound_wittVariables j 1))).congr (by norm_num))
  have h := hI j le_rfl
  rw [linearWittFiltration_neg_pow] at h
  rw [hc]
  exact h

private theorem expandAtSum_eval_mem_coeffBoundSubgroup {ν : ℝ}
    {A : WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Unit => n)}
    (hA : A ∈ weightAtLeast p (fun _ : Unit => n) (PrimeFieldClosure p) 1 ν) :
    expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p)
        (evalWitt (PrimeFieldClosure p) (fun _ : Unit => n)
          (fun _ => linearWittForm p n α β) A) ∈
      coeffBoundSubgroup p (PrimeFieldClosure p) (constantDepth 2 n) n
        (linearWittForm p n α β) ν := by
  rw [mem_weightAtLeast_iff] at hA
  have hmon : ∀ a ∈ A.support,
      expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p)
          (evalWitt (PrimeFieldClosure p) (fun _ : Unit => n)
            (fun _ => linearWittForm p n α β) (monomial a (A.coeff a))) ∈
        coeffBoundSubgroup p (PrimeFieldClosure p) (constantDepth 2 n) n
          (linearWittForm p n α β) ν := by
    intro a ha
    have hprod := prod_mem_coeffBoundSubgroup (p := p) (K := PrimeFieldClosure p)
      (dep := constantDepth 2 n) (n := n) (f := linearWittForm p n α β) a.support
      (fun v => expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p)
        ((linearWittForm p n α β).coeff v.1.2) ^ a v)
      (fun v => (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n))
      (fun v _ => pow_mem_coeffBoundSubgroup (expandAtSum_coeff_mem_coeffBoundSubgroup v.2) _)
    have hw : indexWeight p 1 a =
        ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) := by
      simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply,
        one_mul, coordWeight]
    have heq : expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p)
          (evalWitt (PrimeFieldClosure p) (fun _ : Unit => n)
            (fun _ => linearWittForm p n α β) (monomial a (A.coeff a))) =
        algebraMap (PrimeFieldClosure p)
            (WittCoordinatePolynomial
              (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
              (constantDepth 2 n)) (A.coeff a) *
          ∏ v ∈ a.support, expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p)
            ((linearWittForm p n α β).coeff v.1.2) ^ a v := by
      simp only [evalWitt, aeval_monomial, map_mul, Finsupp.prod, map_prod, map_pow,
        AlgHom.commutes]
    rw [heq]
    refine coeffBoundSubgroup_anti ?_
      (mul_mem_coeffBoundSubgroup (mem_coeffBoundSubgroup_of_nonpos (t := 0) le_rfl _) hprod)
    rw [zero_add, ← hw]
    exact hA a ha
  rw [A.as_sum, map_sum, map_sum]
  exact AddSubgroup.sum_mem _ hmon

end Linear

-- Project 11 · P.M22246 · lines 290–314
/-- Applying a Hasse derivative of weight at most `c` shifts `approximationIdeal` from `ν` to `ν - c`. -/
theorem derivative_shift_approximationIdeal :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeFieldClosure p))
      (Q : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
      (ν c : ℝ) (I : WittMultiIndex (constantDepth 2 n)),
      Q ∈ approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
        (linearWittForm p n α β) ν →
      indexWeight p 1 I ≤ c →
      wittDerivative p (PrimeFieldClosure p) I Q ∈
        approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
          (linearWittForm p n α β) (ν - c) := by
  intro p _ n α β Q ν c I hQ hI
  have hcop : expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p) Q ∈
      coeffBoundSubgroup p (PrimeFieldClosure p) (constantDepth 2 n) n
        (linearWittForm p n α β) ν := by
    unfold approximationIdeal at hQ
    refine Submodule.span_induction
      (p := fun x _ => expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p) x ∈
        coeffBoundSubgroup p (PrimeFieldClosure p) (constantDepth 2 n) n
          (linearWittForm p n α β) ν) ?_ ?_ ?_ ?_ hQ
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
      exact expandAtSum_eval_mem_coeffBoundSubgroup hA
    · simp only [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      simp only [map_add]
      exact add_mem hx hy
    · intro r x _ hx
      simp only [smul_eq_mul, map_mul]
      have h := mul_mem_coeffBoundSubgroup
        (mem_coeffBoundSubgroup_of_nonpos (t := 0) le_rfl
          (expandAtSum p (constantDepth 2 n) (PrimeFieldClosure p) r)) hx
      rwa [zero_add] at h
  rw [wittDerivative_eq_coeff]
  exact approximationIdeal_anti (by linarith) (mem_coeffBoundSubgroup.1 hcop I)

end EffectiveRothReading
