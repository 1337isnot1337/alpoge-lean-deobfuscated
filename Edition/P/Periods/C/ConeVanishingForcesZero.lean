/- Reading edition
Shows a point satisfying all homogeneous relations of a cone family, with zero leading
coordinates where these never vanish together, must be the zero vector.
-/

import P.Periods.D.DegreeBoundsForLinearFibers
import P.AdditionalResults.H.HomogeneousEquationsAndRationalDescent
import P.AdditionalResults.P.PolynomialRecognitionOfConePoints
import P.AdditionalResults.A.AnalyticConeAndPolynomialRoots

namespace PeriodLatticeRealization.ConcreteEstimates.HeightComparison3

open MvPolynomial Transcendence.K

theorem eq_zero_of_cone_relations {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {U : Set E} {φ : E → (ι ⊕ κ) ⊕ μ → ℂ} (h : Cone U φ)
    (ne : ∀ u ∈ U, ∃ l, φ u (.inl (.inl l)) ≠ 0) {y : ι ⊕ κ → ℂ}
    (hy : ∀ R : MvPolynomial (ι ⊕ κ) ℂ, (∀ u ∈ U, ∀ t : ℂ, eval (t • fun p => φ u (.inl p)) R = 0) → eval y R = 0)
    (zero : ∀ l, y (.inl l) = 0) : y = 0 := by
  classical
  rcases U.eq_empty_or_nonempty with hU | ⟨u₀, hu0Mem⟩
  · funext q
    simpa using hy (X q) fun u hu => absurd hu (hU ▸ Set.notMem_empty u)
  let p : U × ℂ → (ι ⊕ κ) ⊕ μ → ℂ := fun a => a.2 • φ a.1
  have mem : ∀ Q : MvPolynomial ((ι ⊕ κ) ⊕ μ) ℂ, (∀ a, eval (p a) Q = 0) ↔ ∀ z ∈ coneImage U φ, eval z Q = 0 :=
    fun Q => ⟨fun k => by rintro _ ⟨u, hu, c, rfl⟩; exact k (⟨u, hu⟩, c), fun k a => k _ ⟨a.1, a.1.2, a.2, rfl⟩⟩
  obtain ⟨R, _, _, _, x, ε, -, hx, ext⟩ := PeriodLatticeRealization.exists_coordinate_domain_of_prime (p := p) (⟨u₀, hu0Mem⟩, 1)
    fun Q Q' k => by simpa only [mem] using vanishes_on_cone_mul_iff_factor h ((mem _).1 k)
  have value : ∀ {τ : Type} (v : τ → R) (Q : MvPolynomial τ ℂ) a, ε a (aeval v Q) = eval (fun k => ε a (v k)) Q :=
    fun v Q a => AlgHom.congr_fun (comp_aeval v (ε a)) Q
  have hEvalValue : ∀ Q a, ε a (aeval x Q) = eval (p a) Q := fun Q a => (value x Q a).trans (by simp only [hx])
  have zero_iff : ∀ Q, aeval x Q = 0 ↔ ∀ a, eval (p a) Q = 0 := fun Q =>
    ⟨fun k a => by rw [← hEvalValue, k, map_zero], fun k => ext _ fun a => (hEvalValue Q a).trans (k a)⟩
  let g : ι → R := fun l => x (.inl (.inl l))
  have int : ∀ j : κ, IsIntegral (Algebra.adjoin ℂ (Set.range g)) (x (.inl (.inr j))) := fun j => by
    have hg : (fun l : ι => ∑ i, (Pi.single (.inl (.inl l)) (1 : ℂ) : (ι ⊕ κ) ⊕ μ → ℂ) i • x i) = g :=
      funext fun l => by simp [Pi.single_apply, g]
    rw [← hg]
    refine PeriodLatticeRealization.is_integral_of_trivial_linear_kernel x (fun l : ι => Pi.single (.inl (.inl l)) (1 : ℂ))
      (fun y' k k' => ?_) (.inl (.inr j))
    by_contra hInlZero
    obtain ⟨u, hu, c, rfl⟩ := h.exists_defining_polynomials hInlZero fun P hP => by
      rw [← sum_homogeneousComponent P, map_sum]
      refine Finset.sum_eq_zero fun d _ => k _ d (homogeneousComponent_isHomogeneous d P) ((zero_iff _).2 fun a => ?_)
      exact Torsion5.eval_component_zero_of_smul_zero (fun s => by rw [smul_smul]; exact hP a.1 a.1.2 (s * a.2)) d
    obtain ⟨l, hl⟩ := ne u hu
    have hkl := k' l
    rw [single_dotProduct, one_mul, Pi.smul_apply, smul_eq_mul] at hkl
    exact hInlZero (by rw [(mul_eq_zero.1 hkl).resolve_right hl, zero_smul])
  funext q
  rcases q with l | j
  · exact zero l
  obtain ⟨P, mon, root⟩ := int j
  have hc : ∀ k, ∃ c : MvPolynomial ι ℂ, aeval g c = (P.coeff k : R) := fun k => by
    exact (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval ℂ g).le (P.coeff k).2)
  choose c hc using hc
  set n := P.natDegree
  let Q : MvPolynomial (ι ⊕ κ) ℂ := X (.inr j) ^ n + ∑ k ∈ Finset.range n, rename Sum.inl (c k) * X (.inr j) ^ k
  have hQ : aeval (fun q => x (.inl q)) Q = 0 := by
    rw [mon.as_sum] at root
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow] at root
    simp only [Q, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_rename]
    convert root using 3 with k
    exact congrArg (· * x (.inl (.inr j)) ^ k) (hc k)
  have cone : ∀ u ∈ U, ∀ t : ℂ, eval (t • fun q => φ u (.inl q)) Q = 0 := fun u hu t => by
    have := (value (fun q => x (.inl q)) Q (⟨u, hu⟩, t)).symm.trans (by rw [hQ, map_zero])
    simp only [hx, p] at this
    exact this
  have hQRay : ∀ s : ℂ, eval (s • y) Q = 0 := fun s => by
    have e : ∀ z : ι ⊕ κ → ℂ, eval z (aeval (fun q => C s * X q) Q) = eval (s • z) Q := fun z => by
      have := AlgHom.congr_fun (comp_aeval (R := ℂ) (fun q => C s * X q) (aeval z)) Q
      simp only [AlgHom.comp_apply, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at this
      exact this
    rw [← e y]
    refine hy _ fun u hu t => ?_
    rw [e, smul_smul]
    exact cone u hu (s * t)
  let F : Polynomial ℂ := Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (eval 0 (c k)) * Polynomial.X ^ k
  have hF : ∀ s : ℂ, F.eval (s * y (.inr j)) = 0 := fun s => by
    have := hQRay s
    have hInlZero : (s • y) ∘ Sum.inl = 0 := funext fun l => by simp [zero l]
    simp only [Q, map_add, map_pow, map_sum, map_mul, eval_X, eval_rename, hInlZero] at this
    simpa [F, Polynomial.eval_finsetSum] using this
  show y (.inr j) = 0
  by_contra hBaseCase9
  have hFZero : F = 0 := Polynomial.funext fun r => by simpa [div_mul_cancel₀ _ hBaseCase9] using hF (r / y (.inr j))
  have hFLeadCoeff : F.coeff n = 1 := by simp [F, Polynomial.coeff_X_pow]
  simp [hFZero] at hFLeadCoeff

end PeriodLatticeRealization.ConcreteEstimates.HeightComparison3
