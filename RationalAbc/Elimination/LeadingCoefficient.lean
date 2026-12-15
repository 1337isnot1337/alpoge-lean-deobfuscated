import RationalAbc.Elimination.EliminationData
import RationalAbc.Elimination.ComplementField
import RationalAbc.Elimination.ParameterSpace
import RationalAbc.Elimination.WeightedFiltration
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# A relation whose leading coefficient uses only the retained variables

Project 11, P.M79590. Original mathematics by Alpöge–Anonymous–Claude.
Localize in the variables outside the image of f. Use the reduced parameter
space to lower the filtration modulo the relation ideal. In the power of
degree s + 1, any term containing a lower-weight error already saves
at least one unit of weight. This yields a finite module and hence a monic
relation for the parameter. Descend that relation to the original ring.
-/

open MvPolynomial Finsupp
noncomputable section
namespace RationalAbcReading.Elimination

section Weight

variable {φ S : Type} [CommRing S] (u : φ → ℕ)

-- Project 11 · P.M79590 · lines 13–18
private theorem weightBound_add {p q : MvPolynomial φ S} {y : ℕ} (hp : NaturalWeightBound u p y) (hq : NaturalWeightBound u q y) :
    NaturalWeightBound u (p + q) y := by
  classical
  intro b hb
  rcases Finset.mem_union.1 (MvPolynomial.support_add hb) with h | h
  exacts [hp b h, hq b h]

-- Project 11 · P.M79590 · lines 20–26
private theorem weightBound_mul {p q : MvPolynomial φ S} {y y' : ℕ} (hp : NaturalWeightBound u p y) (hq : NaturalWeightBound u q y') :
    NaturalWeightBound u (p * q) (y + y') := by
  classical
  intro b hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hb)
  rw [map_add]
  exact add_le_add (hp c hc) (hq d hd)

-- Project 11 · P.M79590 · lines 28–30
private theorem weightBound_mono {p : MvPolynomial φ S} {y y' : ℕ} (hp : NaturalWeightBound u p y) (h : y ≤ y') :
    NaturalWeightBound u p y' :=
  fun b hb => (hp b hb).trans h

-- Project 11 · P.M79590 · lines 32–37
private theorem weightBound_C (c : S) : NaturalWeightBound u (C c : MvPolynomial φ S) 0 := by
  classical
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

-- Project 11 · P.M79590 · lines 39–43
private theorem weightBound_pow {p : MvPolynomial φ S} {y : ℕ} (hp : NaturalWeightBound u p y) (n : ℕ) :
    NaturalWeightBound u (p ^ n) (n * y) := by
  induction n with
  | zero => simpa using weightBound_C u (1 : S)
  | succ n ih => simpa [pow_succ, add_mul] using weightBound_mul u ih hp

-- Project 11 · P.M79590 · lines 45–51
private theorem weightBound_X (v : φ) : NaturalWeightBound u (X v : MvPolynomial φ S) (u v) := by
  classical
  intro b hb
  have hX : (X v : MvPolynomial φ S) = monomial (Finsupp.single v 1) 1 := rfl
  rw [hX] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

-- Project 11 · P.M79590 · lines 53–60
private theorem weightBound_sum {ι : Type} (s : Finset ι) (p : ι → MvPolynomial φ S) {y : ℕ}
    (hp : ∀ i ∈ s, NaturalWeightBound u (p i) y) : NaturalWeightBound u (∑ i ∈ s, p i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b hb; simp at hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact weightBound_add u (hp i (Finset.mem_insert_self _ _)) (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

-- Project 11 · P.M79590 · lines 62–77
private theorem weightBound_pow_remainder (v : φ) (hv : 0 < u v) {q : MvPolynomial φ S}
    (hq : NaturalWeightBound u (q - X v) (u v - 1)) (a : ℕ) : NaturalWeightBound u (q ^ a - X v ^ a) (a * u v - 1) := by
  obtain ⟨w', hw'⟩ : ∃ w', u v = w' + 1 := ⟨u v - 1, by omega⟩
  have hq' : q = (q - X v) + X v := by ring
  rw [hq', add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine weightBound_sum u _ _ fun m hm => ?_
  have hm : m + 1 ≤ a := Finset.mem_range.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, a = m + 1 + k := ⟨a - (m + 1), by omega⟩
  have h1 := weightBound_mul u (weightBound_mul u (weightBound_pow u hq (m + 1)) (weightBound_pow u (weightBound_X u v) (m + 1 + k - (m + 1))))
    (by simpa using weightBound_C u ((m + 1 + k).choose (m + 1) : S))
  refine weightBound_mono u (by simpa using h1) ?_
  rw [hw']
  simp only [Nat.add_sub_cancel]
  apply Nat.le_sub_of_add_le
  nlinarith

end Weight

section Abstract

variable {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]

-- Project 11 · P.M79590 · lines 85–108
private theorem power_mod_lower_filtration (T : Submodule R A) (F : ℕ → Submodule R A) (g : ℕ) (hg : 0 < g)
    (hmul : ∀ y y', F y * F y' ≤ F (y + y')) (hmono : ∀ {y y'}, y ≤ y' → F y ≤ F y')
    (hT : ∀ n, T ^ n ≤ F (n * g)) (n : ℕ) :
    (T ⊔ F (g - 1)) ^ (n + 1) ≤ T ^ (n + 1) ⊔ F ((n + 1) * g - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n + 1 + 1) * g = (n + 1) * g + g := by rw [add_mul, one_mul]
    have hTfirst : T ≤ F g := by simpa using hT 1
    have hgn : g ≤ (n + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have e1 : p * t ∈ T ^ (n + 1 + 1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hp ht
    have e2 : p * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul (hT _ hp) hc))
    have hqt : q * t ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq (hTfirst ht)))
    have hqc : q * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq hc))
    rw [mul_add (p + q) t c, add_mul p q t, add_mul p q c]
    exact add_mem (add_mem (Submodule.mem_sup_left e1) (Submodule.mem_sup_right hqt))
      (add_mem (Submodule.mem_sup_right e2) (Submodule.mem_sup_right hqc))

end Abstract

section Ring

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

-- Project 11 · P.M79590 · lines 116–118
private def shiftConstants (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom Polynomial.CAlgHom).comp shift

-- Project 11 · P.M79590 · lines 120–122
private def extendShift (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (shiftConstants shift) (C Polynomial.X) fun _ => Commute.all _ _

-- Project 11 · P.M79590 · lines 124–126
private def parameterLinearMap (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((shiftConstants shift).restrictScalars K).toLinearMap

-- Project 11 · P.M79590 · lines 128–130
private def shiftedSpace (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (U : Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U.map (parameterLinearMap shift) : Set (MvPolynomial φ (Polynomial (MvPolynomial φ L))))

variable (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))

-- Project 11 · P.M79590 · lines 134–134
private theorem shiftConstants_apply (q : MvPolynomial φ L) : shiftConstants shift q = MvPolynomial.map Polynomial.C (shift q) := rfl

-- Project 11 · P.M79590 · lines 136–137
private theorem extendShift_C (q : MvPolynomial φ L) : extendShift shift (Polynomial.C q) = shiftConstants shift q := by
  simp [extendShift]

-- Project 11 · P.M79590 · lines 139–141
private theorem extendShift_linear (q : MvPolynomial φ L) :
    extendShift shift (Polynomial.monomial 1 q) = C Polynomial.X * shiftConstants shift q := by
  simp [extendShift, mul_comm]

-- Project 11 · P.M79590 · lines 143–145
private theorem mem_shiftedSpace {U : Submodule K (MvPolynomial φ L)} {q : MvPolynomial φ L} (hq : q ∈ U) :
    C Polynomial.X * shiftConstants shift q ∈ shiftedSpace shift U :=
  Submodule.subset_span ⟨q, hq, rfl⟩

-- Project 11 · P.M79590 · lines 147–150
private theorem shiftedSpace_fg {U : Submodule K (MvPolynomial φ L)} (hU : U.FG) : (shiftedSpace shift U).FG := by
  obtain ⟨S, hS⟩ := hU.map (parameterLinearMap shift)
  refine ⟨S, ?_⟩
  rw [shiftedSpace, ← hS, Submodule.span_span_of_tower K]

variable (w : φ → ℕ) (g : ℕ)

-- Project 11 · P.M79590 · lines 154–181
private theorem parameter_mem_filtration {U : Submodule K (MvPolynomial φ L)}
    (hU : Ideal.span (U : Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ WeightedFiltration w g (shiftedSpace shift U) y := by
  classical
  have hbound : ∀ q : MvPolynomial φ (MvPolynomial φ L), ∃ y, NaturalWeightBound w q y :=
    fun q => ⟨q.support.sup (weight w), fun b hb => Finset.le_sup hb⟩
  let J : Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X * shiftConstants shift q ∈ WeightedFiltration w g (shiftedSpace shift U) y}
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        rw [map_add, mul_add]
        exact add_mem (filtration_mono _ _ _ (Nat.le_add_right _ _) hy)
          (filtration_mono _ _ _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := hbound (shift c)
        refine ⟨y' + y, ?_⟩
        have e : C Polynomial.X * shiftConstants shift (c • q) = shiftConstants shift c * (C Polynomial.X * shiftConstants shift q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact filtration_mul _ _ _ _ _ (Submodule.mul_mem_mul (map_mem_filtration _ _ _ hy') hy) }
  have hspanJ : Ideal.span (U : Set (MvPolynomial φ L)) ≤ J := by
    refine Ideal.span_le.2 fun q hq => ?_
    exact ⟨g, generators_le_filtration _ _ _ (mem_shiftedSpace shift hq)⟩
  obtain ⟨y, hy⟩ : (1 : MvPolynomial φ L) ∈ J := hspanJ (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩

end Ring

section Relation

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

-- Project 11 · P.M79590 · lines 191–195
private theorem extendShift_pure_power (v : φ) : extendShift shift (Polynomial.C (X v ^ a v)) =
    X v ^ a v + MvPolynomial.map Polynomial.C (shift (X v) ^ a v - X v ^ a v) := by
  rw [extendShift_C, shiftConstants_apply]
  simp only [map_pow, map_sub, MvPolynomial.map_X]
  ring

-- Project 11 · P.M79590 · lines 197–213
private theorem parameterSpace_bound (hbox : ∀ v, a v * w v = g) (hlead : ∀ v, NaturalWeightBound w (shift (X v) - X v) (w v - 1)) :
    parameterSpace U a ≤ ((WeightedFiltration w g (shiftedSpace shift U) g).restrictScalars K).comap ((extendShift shift).restrictScalars K).toLinearMap := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x hx => ?_)
  · rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars']
    rw [extendShift_C, shiftConstants_apply, map_pow]
    refine map_mem_filtration _ _ _ ?_
    have hw : NaturalWeightBound w (shift (X v)) (w v) := by
      have := weightBound_add w (weightBound_mono _ (hlead v) (Nat.sub_le _ _)) (weightBound_X w v)
      simpa using this
    have := weightBound_pow w hw (a v)
    rwa [hbox v] at this
  · simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars', LinearMap.coe_restrictScalars]
    rw [extendShift_linear]
    exact generators_le_filtration _ _ _ (mem_shiftedSpace shift hx)

-- Project 11 · P.M79590 · lines 215–235
private theorem parameterSpace_power_bound (hbox : ∀ v, a v * w v = g) (hlead : ∀ v, NaturalWeightBound w (shift (X v) - X v) (w v - 1))
    (n : ℕ) : Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ n ≤
      ((WeightedFiltration w g (shiftedSpace shift U) (n * g)).restrictScalars L).comap (extendShift shift).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply, map_one, zero_mul]
    simpa using map_mem_filtration w g (shiftedSpace shift U) (weightBound_C w (1 : MvPolynomial φ L))
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hy' : extendShift shift y ∈ WeightedFiltration w g (shiftedSpace shift U) g :=
      (Submodule.span_le (p := ((WeightedFiltration w g (shiftedSpace shift U) g).restrictScalars L).comap (extendShift shift).toLinearMap)).2
        (fun z hz => by
          have := parameterSpace_bound shift w g a hbox hlead hz
          simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars'] at this ⊢
          exact this) hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply, map_mul]
    rw [add_mul, one_mul]
    exact filtration_mul _ _ _ _ _ (Submodule.mul_mem_mul (ih hx) hy')

end Relation

section Power

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

-- Project 11 · P.M79590 · lines 245–250
private theorem shift_remainder_bound (hg : 0 < g) (hbox : ∀ v, a v * w v = g)
    (hlead : ∀ v, NaturalWeightBound w (shift (X v) - X v) (w v - 1)) (v : φ) :
    NaturalWeightBound w (shift (X v) ^ a v - X v ^ a v) (g - 1) := by
  have hw : 0 < w v := Nat.pos_of_ne_zero fun h => by have := hbox v; rw [h, mul_zero] at this; omega
  have := weightBound_pow_remainder w v hw (hlead v) (a v)
  rwa [hbox v] at this

-- Project 11 · P.M79590 · lines 252–298
private theorem power_bound_mod_ideal (hg : 0 < g) (hbox : ∀ v, a v * w v = g)
    (hlead : ∀ v, NaturalWeightBound w (shift (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (hI0 : C Polynomial.X * shiftConstants shift f₀ ∈ I)
    (hgenerators : ∀ v, X v ^ a v + C Polynomial.X * shiftConstants shift (h v) ∈ I) :
    Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ WeightedFiltration w g (shiftedSpace shift U) ((s + 1) * g - 1)).restrictScalars L).comap
        (extendShift shift).toLinearMap := by
  have hV : Submodule.span L (insert (Polynomial.monomial 1 f₀)
      (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ WeightedFiltration w g (shiftedSpace shift U) (g - 1)).restrictScalars L).comap (extendShift shift).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨v, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
      rw [extendShift_linear]
      exact Submodule.mem_sup_left hI0
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
      rw [map_add, extendShift_pure_power, extendShift_linear]
      rw [show X v ^ a v + MvPolynomial.map Polynomial.C (shift (X v) ^ a v - X v ^ a v) +
          C Polynomial.X * shiftConstants shift (h v) = (X v ^ a v + C Polynomial.X * shiftConstants shift (h v)) +
          MvPolynomial.map Polynomial.C (shift (X v) ^ a v - X v ^ a v) by ring]
      exact Submodule.add_mem_sup (hgenerators v)
        (map_mem_filtration _ _ _ (shift_remainder_bound shift w g a hg hbox hlead v))
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := hV hx
    have hy' := parameterSpace_power_bound shift w g a hbox hlead s hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply] at hx' hy' ⊢
    rw [map_mul]
    obtain ⟨i, hi, e, he, hsplit⟩ := Submodule.mem_sup.1 hx'
    rw [← hsplit, add_mul i e]
    refine Submodule.add_mem_sup (I.mul_mem_right _ hi) ?_
    refine filtration_mono _ _ _ ?_ (filtration_mul _ _ _ _ _ (Submodule.mul_mem_mul he hy'))
    rw [add_mul s 1 g, one_mul]
    omega
  · intro x hx
    have := parameterSpace_power_bound shift w g a hbox hlead j hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply] at this ⊢
    refine Submodule.mem_sup_right (filtration_mono _ _ _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [add_mul s 1 g, one_mul]
    omega

-- Project 11 · P.M79590 · lines 300–347
private theorem reduce_generator_power (hg : 0 < g) (hbox : ∀ v, a v * w v = g)
    (hlead : ∀ v, NaturalWeightBound w (shift (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (hI0 : C Polynomial.X * shiftConstants shift f₀ ∈ I)
    (hgenerators : ∀ v, X v ^ a v + C Polynomial.X * shiftConstants shift (h v) ∈ I) :
    (Submodule.span (MvPolynomial φ L) (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ shiftedSpace shift U) ^ (s + 1) ≤
      I.restrictScalars (MvPolynomial φ L) ⊔ WeightedFiltration w g (shiftedSpace shift U) ((s + 1) * g - 1) := by
  let T : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) := Submodule.span _
    ((Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L)))).map (extendShift shift).toLinearMap : Set _)
  have hmapT : ∀ y ∈ Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L))), extendShift shift y ∈ T :=
    fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have hTpow : ∀ n, T ^ n ≤ WeightedFiltration w g (shiftedSpace shift U) (n * g) := by
    intro n
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact parameterSpace_power_bound shift w g a hbox hlead n hy
  have happrox : Submodule.span (MvPolynomial φ L) (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ shiftedSpace shift U ≤
      T ⊔ WeightedFiltration w g (shiftedSpace shift U) (g - 1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hY : (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) = extendShift shift (Polynomial.C (X v ^ a v)) -
          MvPolynomial.map Polynomial.C (shift (X v) ^ a v - X v ^ a v) := by
        rw [extendShift_pure_power]; ring
      simp only [SetLike.mem_coe]
      rw [hY]
      exact Submodule.sub_mem_sup (hmapT _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩))))
        (map_mem_filtration _ _ _ (shift_remainder_bound shift w g a hg hbox hlead v))
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e : parameterLinearMap (K := K) shift q = extendShift shift (Polynomial.monomial 1 q) := by
        rw [extendShift_linear]; rfl
      rw [e]
      exact hmapT _ (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map_of_mem hq)))
  have hdrop : T ^ (s + 1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ WeightedFiltration w g (shiftedSpace shift U) ((s + 1) * g - 1) := by
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact power_bound_mod_ideal shift w g a hg hbox hlead f₀ h s hs I hI0 hgenerators hy
  calc _ ≤ (T ⊔ WeightedFiltration w g (shiftedSpace shift U) (g - 1)) ^ (s + 1) := pow_le_pow_left' happrox _
    _ ≤ T ^ (s + 1) ⊔ WeightedFiltration w g (shiftedSpace shift U) ((s + 1) * g - 1) :=
      power_mod_lower_filtration T _ g hg (filtration_mul _ _ _) (filtration_mono _ _ _) hTpow s
    _ ≤ _ := sup_le hdrop le_sup_right

end Power

-- Project 11 · P.M79590 · lines 351–399
theorem construct_leading_coefficient_relation : LeadingCoefficientReduction := by
  intro dependence hnorm σ φ K _ _ _ _ w f τ U a γ g hdata
  classical
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) hdata.lt
  have ha : ∀ v, a v ≠ 0 := fun v h => by have := hdata.box v; rw [h, zero_mul] at this; omega
  -- Choose generators over the complementary fraction field.
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := choose_parameter_relations (K := K) (L := ComplementField f K) dependence hnorm
    (U.map (localizeComplement f).toLinearMap) (hdata.fg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh hpreimage using fun v => Submodule.mem_map.1 (hh₁ v)
  simp only [AlgHom.toLinearMap_apply] at hs hpreimage
  have hlift : ∀ Q, localizeCoefficients f (parameterShift τ Q) = C Polynomial.X * shiftConstants (localizedShift f τ) (localizeComplement f Q) := by
    intro Q
    rw [shiftConstants_apply, localizedShift_commutes f τ hdata.shift.base]
    simp only [localizeCoefficients, parameterShift, map_mul, MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X,
      MvPolynomial.map_map]
    rw [show (Polynomial.mapRingHom (localizeComplement f (K := K)).toRingHom).comp Polynomial.C =
        Polynomial.C.comp (localizeComplement f (K := K)).toRingHom from RingHom.ext fun x => Polynomial.map_C _]
  have hlead : ∀ v, NaturalWeightBound (w ∘ f) (localizedShift f τ (X v) - X v) ((w ∘ f) v - 1) := by
    intro v β hβ
    have h1 : localizedShift f τ (X v) - X v = MvPolynomial.map (localizeComplement f (K := K)).toRingHom (τ (X (f v)) - X v) := by
      simp [localizedShift, map_sub]
    rw [h1] at hβ
    have := hdata.shift.lead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  -- A complementary witness becomes a unit, so the image generates the unit ideal.
  have hunit : Ideal.span ((U.map (localizeComplement f).toLinearMap : Submodule K (MvPolynomial φ (ComplementField f K))) :
      Set (MvPolynomial φ (ComplementField f K))) = ⊤ := by
    obtain ⟨R, hR, hRne, hRs⟩ := hdata.hasWitness
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (localized_witness_unit f hRne hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (parameterShift τ f₀) (Set.range fun v => X v ^ a v + parameterShift τ (h v))
  have hI0 : C Polynomial.X * shiftConstants (localizedShift f τ) (localizeComplement f f₀) ∈ Ideal.span (localizeCoefficients f '' G) := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have hgenerators : ∀ v, X v ^ a v + C Polynomial.X * shiftConstants (localizedShift f τ) (h₁ v) ∈ Ideal.span (localizeCoefficients f '' G) := by
    intro v
    rw [← hpreimage v, ← hlift]
    have e : localizeCoefficients f (X v ^ a v + parameterShift τ (h v)) = X v ^ a v + localizeCoefficients f (parameterShift τ (h v)) := by
      simp [localizeCoefficients]
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  -- First obtain a monic relation over the field, then clear denominators.
  obtain ⟨p, hp, hpI⟩ := monic_relation_of_filtration (w ∘ f) g _ a s _ hg hdata.box
    (shiftedSpace_fg (localizedShift f τ) (hdata.fg.map _))
    (reduce_generator_power (localizedShift f τ) (w ∘ f) g a hg hdata.box hlead _ h₁ s hs _ hI0 hgenerators)
    (parameter_mem_filtration (localizedShift f τ) (w ∘ f) g hunit)
  obtain ⟨M, hlc, hMs, hMI⟩ := descend_monic_relation f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, hlc, hMs, hMI⟩

end RationalAbcReading.Elimination
