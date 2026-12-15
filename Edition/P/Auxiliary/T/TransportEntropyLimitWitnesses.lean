/- Reading edition
Uses compactness of the unit cube and continuity of transport entropy to pass supporting
inequalities and approximate entropy bounds to a limiting transport matrix.
-/

module

public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals

@[expose] public section

open Filter Topology Set
noncomputable section
namespace AuxiliaryTheory.TransportEntropy

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}

def ResidueVector (ρ κ : Type) : Set (ρ → κ → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc 0 1

omit [Fintype ρ] [Fintype κ] in
theorem isCompact_unitCube : IsCompact (ResidueVector ρ κ) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem mem_of_transport (h : IsTransport v sh w) : w ∈ ResidueVector ρ κ := fun j _ i _ =>
  ⟨h.nonneg j i, (Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)).trans_eq (h.row j)⟩

theorem continuous_transportEntropy2 (v : Matrix ρ κ ℤ) : Continuous fun w : ρ → κ → ℝ => transportEntropy v w := by
  unfold transportEntropy
  fun_prop

theorem isTransport_limit_and_tendsto_cols {I : Type*} {l : Filter I} [l.NeBot] {s : I → κ → ℝ} {u : I → ρ → κ → ℝ}
    (h : ∀ᶠ i in l, IsTransport v (s i) (u i)) {w : ρ → κ → ℝ} (lim : Tendsto u l (𝓝 w)) :
    IsTransport v (fun k => ∑ j, w j k) w ∧ ∀ k, Tendsto (fun i => s i k) l (𝓝 (∑ j, w j k)) := by
  have entry : ∀ j k, Tendsto (fun i => u i j k) l (𝓝 (w j k)) := fun j k =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim j) k
  refine ⟨⟨fun j k => ge_of_tendsto (entry j k) (h.mono fun i hi => hi.nonneg j k), fun j k hEntryCondition => ?_, fun j => ?_,
    fun _ => rfl⟩, fun k => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (entry j k) tendsto_const_nhds (h.mono fun i hi => hi.supp j k hEntryCondition)
  · exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k _ => entry j k) tendsto_const_nhds
      (h.mono fun i hi => hi.row j)
  · exact (tendsto_finsetSum _ fun j _ => entry j k).congr' (h.mono fun i hi => hi.col k)

theorem exists_transport_of_tendsto {I : Type*} {l : Filter I} [l.NeBot] {β₀ : κ → ℝ} {J : I → (κ → ℝ) → ℝ}
    {J' : (κ → ℝ) → ℝ} {d e : I → ℝ} {d' : ℝ} (hIndexJ : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β)))
    (hd : Tendsto d l (𝓝 d')) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ IsTransport v sh w ∧
      d i ≤ transportEntropy v w + e i) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ IsTransport v sh w ∧ d' ≤ transportEntropy v w := by
  obtain ⟨s, hs⟩ := h.choice
  obtain ⟨u, hu⟩ := hs.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hu := hu.filter_mono hU
  obtain ⟨w, -, lim⟩ := isCompact_unitCube.ultrafilter_le_nhds' (U.map u) (hu.mono fun i hi => mem_of_transport hi.2.1)
  obtain ⟨hLimitProperty, share⟩ := isTransport_limit_and_tendsto_cols (hu.mono fun i hi => hi.2.1) lim
  refine ⟨_, w, fun β => ?_, hLimitProperty, ?_⟩
  · exact le_of_tendsto_of_tendsto
      (((hIndexJ β₀).mono_left hU).add (tendsto_finsetSum _ fun k _ => (share k).mul_const _))
      ((hIndexJ β).mono_left hU) (hu.mono fun i hi => hi.1 β)
  · have hSumTendsto := (((continuous_transportEntropy2 v).tendsto w).comp lim).add (he.mono_left hU)
    rw [add_zero] at hSumTendsto
    exact le_of_tendsto_of_tendsto (hd.mono_left hU) hSumTendsto (hu.mono fun i hi => hi.2.2)

end AuxiliaryTheory.TransportEntropy
