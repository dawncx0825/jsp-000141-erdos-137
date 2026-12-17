import PriceLeafGrid
import PriceLaws
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : ℝ} (v : FinPlace E)
  (a : Mesh X) (m : Mesh v.resPrime.val) {r : ℕ}
  (hm : ∀ x ∈ anchors a r v.resPrime.val, 1 ≤ x → x < v.resPrime.val → x ∈ m.s)
  (V : Actual E) (hk : ∀ σ, knots 1 X (V σ) ⊆ a.s)
  (τ : ↥m.s → ℝ) (ht : ∀ l, τ l ∈ Set.Ioo (1/(m.band l).hi) (1/(m.band l).lo))
  {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (σ : Gal(E/ℚ))

def leafStrip (s : Fin (r+1) × ↥m.s) :=
  ((m.band s.2).scale c hc).scale (freq v κ s.1.val) (freq_pos hκ)

def leafSet (r : ℕ) : Finset (Fin (r+1) × ↥m.s) :=
  univ.filter fun s => 0 < marks v r X (τ s.2) V (s.1,σ)

include hm hk ht in
theorem leaf_atlas (hd : Nat.log v.resPrime.val ⌊X⌋₊ ≤ r)
    (x : ↥a.s) (hx : x ∈ a.active V σ) :
    ∀ z ∈ (a.band x).scale (c*κ) (mul_pos hc hκ), ∃ s ∈ leafSet (X:=X) v m V τ σ r,
      z ∈ leafStrip v m hκ hc s := by
  intro z hz
  let u := z/(c*κ)
  have hu : z = c*κ*u := (mul_div_cancel₀ _ (mul_pos hc hκ).ne').symm
  rw [hu,Band.mul_mem_scale] at hz
  have h₁ := (a.ge _ x.property).trans hz.1
  have h₂ := hz.2.trans_le (a.top _ x.property)
  have he := (a.stable _ (hk σ) x.property hz.1 hz.2).trans (mem_filter.mp hx).2
  obtain ⟨j,l,y,hy,h,hm'⟩ := leaf_point v a m hm V hk τ ht hd σ h₁ h₂ he
  refine ⟨(j,l),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · exact zero_lt_one.trans_eq hm'.symm
  have eq : z = freq v κ j.val * (c*y) := by rw [hu,← h,freq];ring
  change z ∈ ((m.band l).scale c hc).scale (freq v κ j.val) (freq_pos hκ)
  rw [eq,Band.mul_mem_scale,Band.mul_mem_scale]
  exact hy

variable {v} {L : ScaledModel v κ} {W : World L.series} {I : Sector} {H : ℝ}

theorem realizes_cover [Profiles] {ι : Type} {S : Finset ι} (D : Band) (g : ι → Band)
    {x : W.Val (fun _ => 𝓞 E)} (hc : ∀ z ∈ D, ∃ i ∈ S, z ∈ g i)
    (h : ∀ i ∈ S, L.RealizesProfile W (.full I) ((g i).up 0 H) x) :
    L.RealizesProfile W (.full I) (D.up 0 H) x := by
  refine ScaledModel.RealizesProfile.of_cover (s:=S) (f:=fun i => (g i).up 0 H)
    h (fun i _ => ((g i).window_up ..).toRadial) (D.window_up ..).toRadial ?_
  intro z _
  by_cases hz : z ∈ D
  · obtain ⟨i,hi,he⟩ := hc z hz
    exact ⟨i,hi,by rw [D.up_of_mem _ _ hz,(g i).up_of_mem _ _ he]⟩
  obtain ⟨i,hi,_⟩ := hc D.lo ⟨le_rfl,D.lt⟩
  refine ⟨i,hi,?_⟩
  rw [D.up_of_notMem _ _ hz]
  by_cases he : z ∈ g i
  · rw [(g i).up_of_mem _ _ he];exact le_max_left ..
  rw [(g i).up_of_notMem _ _ he]
end
end Erdos137.Price
#print axioms Erdos137.Price.leaf_atlas
#print axioms Erdos137.Price.realizes_cover
