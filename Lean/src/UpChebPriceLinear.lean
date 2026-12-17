import UpChebPriceNarrow
import UpChebPriceStitch
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up Erdos137.Price
open NeutralSubstitution (logBand logBand_lo logBand_hi)
open scoped Topology Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {b : ℝ} (m : Mesh b) (V : Actual E) (σ : Gal(E/ℚ))
    {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)

open ProbeCalculus Cone WindowPrice Profile
open NeutralSubstitution (prime_pos prime_log_pos)
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
   {x : X → 𝓞 E} (hx : A.Typed I x) {κ c H : ℝ} (hk : 0 < κ) (hc : 0 < c)
   {v : FinPlace E} {D : Band}

omit [IsGalois ℚ E] in
theorem previous_join {D₁ D₂ : Band} (hl : D.lo = D₁.lo) (ha : D₁.hi = D₂.lo)
    (hu : D.hi = D₂.hi) (L : ScaledModel v κ) :
    (previous σ hx hk hc H D).read L ≤ (previous σ hx hk hc H D₁).read L ⊔
      (previous σ hx hk hc H D₂).read L := by
  refine Read.le_iff.mpr fun W z hz => ?_
  have h := hz.assigns
  simp only [previous,World.sees_sup,Test.read_win,Win.sees_read,h,true_and,
    Win.slope_one (w:=Win.marker _ _ _) rfl,Band.lid_zero] at hz ⊢
  simp only [Win.marker] at hz ⊢
  let g : Bool → Band := fun k => (if k then D₁ else D₂).scale (c*κ) (mul_pos hc hk)
  refine realizes_cover (L:=L) (W:=W) (I:=I) (H:=H) (S:=univ) (D.scale (c*κ) (mul_pos hc hk)) g ?_ ?_
  · intro r hr
    rw [Band.mem_scale,Band.mem_iff,hl,hu] at hr
    rcases lt_or_ge (r/(c*κ)) D₁.hi with h'|h'
    · exact ⟨true,mem_univ _,(D₁.mem_scale _ _).mpr ⟨hr.1,h'⟩⟩
    exact ⟨false,mem_univ _,(D₂.mem_scale _ _).mpr ⟨ha.ge.trans h',hr.2⟩⟩
  rintro (_|_) _
  · exact hz.2
  exact hz.1

variable {m V σ}
theorem earnsOn.charge {r : ℝ} (hr : earnsOn m V σ v D r) (lower : Jets.Lower E)
    (hu : v.abv (discr E) = 1) (hh : 0 ≤ H)
    (ht : log v.resPrime.val ≤ v.resPrime.val * c * H) :
    WarmUB v κ (previous σ hx hk hc H D) (leafWindows hx m V hk hc H)
      (I.mass * (D.len * H - r/c)) := by
  induction hr with
  | single h => exact h.charge hx hk hc lower hu hh ht
  | @join D D₁ D₂ r₁ r₂ hl ha hh _ _ ih₁ ih₂ =>
    intro L
    have h := (ih₁ L).sup (ih₂ L)
    rw [sup_idem,← map_add] at h
    rw [show I.mass * (D.len * H - (r₁+r₂)/c) =
        I.mass * (D₁.len * H - r₁/c) + I.mass * (D₂.len * H - r₂/c) by
          simp only [Band.len_eq,hl,ha,hh]
          ring]
    exact h.mono (previous_join σ hx hk hc hl ha hh L) le_rfl

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.earnsOn.charge
