/- Reading edition
Defines componentwise homogenization and homogeneous-component maps on polynomial vectors,
proves their basic identities and injectivity under degree bounds, and shows a stabilizing
filtration decomposes as a + X·b.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.PolynomialTraceGeneration
open Polynomial

variable {k : Type} [Field k] {d : ℕ}

def hWitness (n : ℕ) : (Fin d → k[X]) →ₗ[k] (Fin d → MvPolynomial (Fin 2) k) :=
  LinearMap.pi fun a => (homogenizeLM n).comp (LinearMap.proj a)

theorem homogenize_vec_apply (n : ℕ) (v : Fin d → k[X]) (a : Fin d) : hWitness n v a = (v a).homogenize n := rfl

def homogeneousComponentPi (n : ℕ) : (Fin d → MvPolynomial (Fin 2) k) →ₗ[k] (Fin d → MvPolynomial (Fin 2) k) :=
  LinearMap.pi fun a => (MvPolynomial.homogeneousComponent n).comp (LinearMap.proj a)

theorem component_vec_apply (n : ℕ) (v : Fin d → MvPolynomial (Fin 2) k) (a : Fin d) :
    homogeneousComponentPi n v a = MvPolynomial.homogeneousComponent n (v a) := rfl

def mulXPi : (Fin d → k[X]) →ₗ[k] (Fin d → k[X]) :=
  LinearMap.pi fun a => (LinearMap.mulLeft k (X : k[X])).comp (LinearMap.proj a)

theorem mul_x_vec_eq_smul (v : Fin d → k[X]) : mulXPi v = (X : k[X]) • v := rfl

theorem component_homogenize_vec_self (n : ℕ) (v : Fin d → k[X]) : homogeneousComponentPi n (hWitness n v) = hWitness n v :=
  funext fun _ => MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_homogenize _)

theorem homogenize_vec_injective_of_deg_le {n : ℕ} {u v : Fin d → k[X]} (hu : ∀ a, (u a).natDegree ≤ n) (hv' : ∀ a, (v a).natDegree ≤ n)
    (e : hWitness n u = hWitness n v) : u = v := funext fun a => by
  have h := congrFun e a
  rw [homogenize_vec_apply, homogenize_vec_apply, ← sub_eq_zero, ← homogenize_sub,
    homogenize_eq_zero_iff (by simpa using natDegree_sub_le_of_le (hu a) (hv' a))] at h
  exact sub_eq_zero.1 h

theorem component_monomial_smul_homogenize (N m : ℕ) (u : Fin 2 →₀ ℕ) (r : k) (w : Fin d → k[X]) (hw : ∀ a, (w a).natDegree ≤ m) :
    homogeneousComponentPi N (MvPolynomial.monomial u r • hWitness m w) =
      if N = u 0 + u 1 + m then r • hWitness N ((X : k[X]) ^ u 0 • w) else 0 := by
  have e : ∀ a, MvPolynomial.monomial u r * (w a).homogenize m =
      MvPolynomial.C r * (((X : k[X]) ^ u 0 * w a).homogenize (u 0 + u 1 + m)) := fun a => by
    rw [homogenize_mul _ _ ((natDegree_X_pow_le _).trans (Nat.le_add_right _ (u 1))) (hw a),
      homogenize_X_pow (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    ring
  split_ifs with hN
  · funext a
    rw [component_vec_apply, Pi.smul_apply, smul_eq_mul, homogenize_vec_apply, e, MvPolynomial.homogeneousComponent_C_mul, ← hN,
      MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_homogenize _), Pi.smul_apply, homogenize_vec_apply,
      MvPolynomial.C_mul']
    rfl
  · funext a
    rw [component_vec_apply, Pi.smul_apply, smul_eq_mul, homogenize_vec_apply, e, MvPolynomial.homogeneousComponent_C_mul,
      MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_homogenize _),
      ite_eq_right_iff.2 (fun h => absurd h hN), mul_zero]
    rfl

variable {C : ℕ} (T : ℕ → Submodule k (Fin d → k[X]))

theorem X_pow_smul_mem (hXStep3 : ∀ n, ∀ v ∈ T n, (X : k[X]) • v ∈ T (n + 1)) {m : ℕ} {w : Fin d → k[X]} (hw : w ∈ T m) :
    ∀ i, (X : k[X]) ^ i • w ∈ T (m + i)
  | 0 => by simpa using hw
  | i + 1 => by rw [pow_succ', mul_smul, ← add_assoc]; exact hXStep3 _ _ (X_pow_smul_mem hXStep3 hw i)

theorem eventually_eq_add_X_smul (deg : ∀ n, ∀ v ∈ T n, ∀ a, (v a).natDegree ≤ n + C) (mono : ∀ n, T n ≤ T (n + 1))
    (hXStep3 : ∀ n, ∀ v ∈ T n, (X : k[X]) • v ∈ T (n + 1)) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ v ∈ T (n + 1), ∃ a ∈ T n, ∃ b ∈ T n, v = a + (X : k[X]) • b := by
  classical
  have mono' : ∀ {m n}, m ≤ n → T m ≤ T n := fun h => monotone_nat_of_le_succ mono h
  set S : Set (Fin d → MvPolynomial (Fin 2) k) := ⋃ n, hWitness (n + C) '' (T n) with hS
  obtain ⟨s, hs, hSpanEq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial (Fin 2) k) S))
  have hmem : ∀ z ∈ S, ∃ m, ∃ w ∈ T m, hWitness (m + C) w = z := fun z hz => by
    obtain ⟨m, w, hw, e⟩ := Set.mem_iUnion.1 hz
    exact ⟨m, w, hw, e⟩
  let μ : (Fin d → MvPolynomial (Fin 2) k) → ℕ := fun z => if h : z ∈ S then (hmem z h).choose else 0
  refine ⟨s.sup μ, fun n hn v hv' => ?_⟩
  set U := T n ⊔ (T n).map (mulXPi (k := k) (d := d)) with hU
  set M := U.map (hWitness (n + 1 + C)) with hM
  have single_coordinate_condition : ∀ m w, w ∈ T m → m ≤ n → ∀ i j, i + j + m = n + 1 → (X : k[X]) ^ i • w ∈ U := by
    intro m w hw hmn i j hij
    rcases i with _ | i
    · rw [pow_zero, one_smul]; exact Submodule.mem_sup_left (mono' (by omega) hw)
    · refine Submodule.mem_sup_right (Submodule.mem_map.2 ⟨(X : k[X]) ^ i • w, mono' (by omega) (X_pow_smul_mem T hXStep3 hw i), ?_⟩)
      rw [mul_x_vec_eq_smul, pow_succ', mul_smul]
  have key : ∀ z ∈ Submodule.span (MvPolynomial (Fin 2) k) (s : Set _), ∀ c : MvPolynomial (Fin 2) k,
      homogeneousComponentPi (n + 1 + C) (c • z) ∈ M := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      have hzMem : z ∈ S := hs hz
      obtain ⟨hw, e⟩ := (hmem z hzMem).choose_spec.choose_spec
      set m := (hmem z hzMem).choose
      have hm : m ≤ n := le_trans (by simpa [μ, hzMem] using Finset.le_sup (f := μ) hz) hn
      intro c
      induction c using MvPolynomial.induction_on' with
      | monomial u r =>
        rw [← e, component_monomial_smul_homogenize _ _ _ _ _ (deg m _ hw)]
        split_ifs with hN
        · exact M.smul_mem r (Submodule.mem_map_of_mem (single_coordinate_condition m _ hw hm (u 0) (u 1) (by omega)))
        · exact M.zero_mem
      | add p q hp hq => rw [add_smul, map_add]; exact M.add_mem hp hq
    | zero => intro c; simp
    | add x y _ _ hx hy => intro c; rw [smul_add, map_add]; exact M.add_mem (hx c) (hy c)
    | smul c' x _ hx => intro c; rw [smul_smul]; exact hx _
  have h1 : hWitness (n + 1 + C) v ∈ Submodule.span (MvPolynomial (Fin 2) k) (s : Set _) :=
    hSpanEq ▸ Submodule.subset_span (Set.mem_iUnion.2 ⟨n + 1, v, hv', rfl⟩)
  have h2 := key _ h1 1
  rw [one_smul, component_homogenize_vec_self] at h2
  obtain ⟨u, hu, e⟩ := Submodule.mem_map.1 h2
  have hNatDegreeBound : ∀ u ∈ U, ∀ a, (u a).natDegree ≤ n + 1 + C := by
    intro u hu a
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hz
    rw [Pi.add_apply, mul_x_vec_eq_smul, Pi.smul_apply, smul_eq_mul]
    refine natDegree_add_le_of_degree_le (by have := deg n y hy a; omega) ?_
    refine (natDegree_mul_le).trans ?_
    have := deg n b hb a
    have := natDegree_X_le (R := k)
    omega
  obtain rfl := homogenize_vec_injective_of_deg_le (hNatDegreeBound u hu) (fun a => by have := deg (n + 1) v hv' a; omega) e
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hz
  exact ⟨a, ha, b, hb, by rw [mul_x_vec_eq_smul]⟩

end ArithmeticCore.Pipeline.PolynomialTraceGeneration
