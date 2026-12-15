/- Reading edition
Defines a von Mangoldt type weight on prime powers p^j equal to log p times the sum of
class weights over group elements whose j-th power is σ.
-/

module

public import P.Zeta.C.ChebotarevStylePrimeSums

@[expose] public section

namespace ZetaTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

noncomputable def vonMangoldtClassWeight (sh : G → ℕ → ℝ) (σ : G) (pj : ℕ × ℕ) : ℝ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 then
    Real.log pj.1 * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ pj.2 = σ), sh c pj.1
  else 0

end ZetaTheory
