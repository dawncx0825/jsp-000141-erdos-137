import UpBulk

namespace Erdos137.Up
open NumberField Finset Real Filter Erdos137.Price Erdos137.Relative.Joint
open scoped Classical BigOperators Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  (A : Arrangement hζ V U fee D)

variable {J : Type} [Fintype J] [Nonempty J]

theorem allMarkers_mean (W : J → ℝ) (old : J → Parts X Z → ℝ) :
    (𝔼 j, allMarkers hζ t V fee D (W j) (old j)) =
      allMarkers hζ t V fee D (𝔼 j, W j) (fun l => 𝔼 j, old j l) := by
  simp only [all_markers,past,expect_add_distrib,expect_const univ_nonempty,
    expect_sum_comm,← expect_mul,← mul_expect,← expect_div]

theorem toll_cutoff (ht : 1 ≤ t) {δ : ℝ} (hd : 0 < δ) :
    ∃ y : I → Parts X Z → ℝ, ∀ Y, y ≤ Y →
      ∀ {κ : ℝ} (hk : 0 < κ) (W : ℝ) (old : Parts X Z → ℝ),
      (∀ i l, log (Y i l) = offset hζ V fee D W old i l) →
      toll hζ V U fee D A hk Y ≤ allMarkers hζ t V fee D W old + δ := by
  apply eventually_atTop.1
  apply toll_bound hζ V U fee D A ht (fun Y => Y) _ hd
  intro i l
  exact tendsto_atTop.2 fun b => (eventually_ge_atTop (fun _ _ => b)).mono fun _ ha => ha i l

theorem toll_mean (ht : 1 ≤ t) {δ : ℝ} (hd : 0 < δ) :
    ∃ y : I → Parts X Z → ℝ, ∀ {J : Type} [Fintype J] [Nonempty J]
      (Y : J → I → Parts X Z → ℝ), (∀ j, y ≤ Y j) →
      ∀ {κ : ℝ} (hk : 0 < κ) (W : J → ℝ) (old : J → Parts X Z → ℝ),
      (∀ j i l, log (Y j i l) = offset hζ V fee D (W j) (old j) i l) →
      (𝔼 j, toll hζ V U fee D A hk (Y j)) ≤
        allMarkers hζ t V fee D (𝔼 j, W j) (fun l => 𝔼 j, old j l) + δ := by
  obtain ⟨y,hy⟩ := toll_cutoff hζ V U fee D A ht hd
  refine ⟨y,?_⟩
  intro J _ _ Y hY κ hk W old he
  rw [← allMarkers_mean hζ V fee D W old,← expect_const (s:=(univ : Finset J)) univ_nonempty δ,
    ← expect_add_distrib]
  exact expect_le_expect fun j _ => hy _ (hY j) hk _ _ (he j)

end
end Erdos137.Up
#print axioms Erdos137.Up.allMarkers_mean
#print axioms Erdos137.Up.toll_mean
