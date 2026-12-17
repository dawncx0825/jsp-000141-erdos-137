import UpMixedBlock
import UpPaired

namespace Erdos137.Up
open Erdos137.Shift Erdos137.Shift.Band Erdos137.Scalar.Sink Erdos137.Price Erdos137.Relative
open NumberField Finset
open scoped Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] {X M Z : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) {hf : (X:ℝ) < M-1}
  {a : (ZMod M)ˣ} {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  {Y : ℝ} (Q : Lines J (orbit hm hf a) Y Z)
  (w k l : ℕ)

def crossLine (b : Bool) (σ τ : Gal(E/ℚ)) :=
  ∑ c : Cell X, ∫ u in left c..right c,
    Scalar.Sink.inner b (fun v => -AtCut.signed hζ hm act Q w k l σ τ u v) X u

def localBlock (b : Bool) (σ τ : Gal(E/ℚ)) :=
  let V := col (rowIn hζ hm act Q w k l)
  let P := col (rowOut hζ hm act Q w k l)
  netBlock 1 X 1 X (archK b) (V σ) (V τ) (P σ) (P τ)

def whole (b : Bool) (σ τ : Gal(E/ℚ)) :=
  let V := col (rowIn hζ hm act Q w k l)
  let P := col (rowOut hζ hm act Q w k l)
  netBlock 1 Y 1 Y (archK b) (V σ) (V τ) (P σ) (P τ)

variable (hx : 1 ≤ X) (ht : (X:ℝ) ≤ Y)

include hx ht in
theorem cross_line (b : Bool) (σ τ : Gal(E/ℚ)) :
    let V := col (rowIn hζ hm act Q w k l)
    let P := col (rowOut hζ hm act Q w k l)
    netBlock 1 X X Y (archK b) (V σ) (V τ) (P σ) (P τ) =
      crossLine hζ hm act Q w k l b σ τ := by
  intro V P
  refine mixed_block _ _ _ _ b hx ht (fun u v => -AtCut.signed hζ hm act Q w k l σ τ u v) ?_
  intro u v _ hu _
  split
  · rename_i hv
    exact congrArg Neg.neg (paired hζ hm act Q w k l σ τ (hu.trans_le ht) hv).symm
  rename_i hv
  rw [signed_high hζ hm act Q w k l σ τ u v (le_of_not_gt hv),neg_zero]

variable (side : J → Bool) (hi : Function.Injective act)
  (ho : ∀ j, (orbit hm hf a).side (side j) = hζ.autToPow ℚ (act j))
  (hw : 2*Z ≤ k*w) (hT : (Q.T l).tag = fun s => (side s.1,s.2))
  (hD : (Q.D l).tag = fun s => (side s.1,s.2))

include hx ht hi ho hw hT hD in
theorem line_kernel (b : Bool) (σ τ : Gal(E/ℚ)) :
    whole hζ hm act Q w k l b σ τ =
      localBlock hζ hm act Q w k l b σ τ + crossLine hζ hm act Q w k l b σ τ +
      crossLine hζ hm act Q w k l b τ σ := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  rw [← cross_line hζ hm act Q w k l hx ht b σ τ,← cross_line hζ hm act Q w k l hx ht b τ σ]
  let V := col (rowIn hζ hm act Q w k l)
  let P := col (rowOut hζ hm act Q w k l)
  refine kernel_total (V σ) (V τ) (P σ) (P τ) b hx' ht ?_
  intro u v hu hu' hv hv'
  have hp := zero_lt_one.trans_le (hx'.trans hu)
  have hp' := zero_lt_one.trans_le (hx'.trans hv)
  dsimp only [V,P]
  rw [paired hζ hm act Q w k l σ τ hu' hv',
    AtCut.signed_eq hζ hm act side hi ho ht Q w k l _ _ hp hp' hT hD,
    AtCut.beyond hζ act σ hp hu,AtCut.beyond hζ act τ hp' hv]
  exact Request.netDot_ext _ _ _ _ (by rw [Q.ht]; exact hw) (by rw [Q.hd]; exact hw) _ _

include hi ho ht hw hT hD hx in
theorem absent_whole (b : Bool) (σ τ : Gal(E/ℚ)) (hs : σ ∉ Set.range act)
    (hr : τ ∉ Set.range act) :
    whole hζ hm act Q w k l b σ τ = 0 := by
  have hy : 1 ≤ Y := le_trans (by exact_mod_cast hx : 1 ≤ (X:ℝ)) ht
  refine net_zero hy hy _ _ _ _ ?_ _
  intro u v hu hu' hv hv'
  have off (g : Gal(E/ℚ)) (hg : g ∉ Set.range act) (y : ℝ) :
      slot act X (hζ.autToPow ℚ) g y = .inr (hζ.autToPow ℚ g,y) := by
    have hn : ¬ ∃ s : J × Cell X, matchesSlot act g y s := fun ⟨s,hs⟩ => hg ⟨s.1,hs.1⟩
    rw [slot,dite_eq_right hn]
  rw [paired hζ hm act Q w k l σ τ hu' hv',
    AtCut.signed_eq hζ hm act side hi ho ht Q w k l _ _
      (zero_lt_one.trans_le hu) (zero_lt_one.trans_le hv) hT hD, off σ hs, off τ hr]
  exact Request.netDot_ext _ _ _ _ (by rw [Q.ht]; exact hw) (by rw [Q.hd]; exact hw) _ _

include hi ho ht hT hD hx in
theorem local_eq (b : Bool) (j z : J) :
    localBlock hζ hm act Q w k l b (act j) (act z) =
      ∑ s : Cell X, ∑ t : Cell X,
        (Q.T l).netDot (Q.D l) w k (.inl (j,s)) (.inl (z,t)) * Scalar.Core.rect (archK b) s t := by
  refine net_core (by exact_mod_cast hx : 1 ≤ (X:ℝ)) _ _ _ _
    (fun s t => (Q.T l).netDot (Q.D l) w k (.inl (j,s)) (.inl (z,t))) ?_ _
  intro u v hu hu' hv hv'
  have hu0 := zero_lt_one.trans_le hu
  have hv0 := zero_lt_one.trans_le hv
  have H (i : J) {x : ℝ} (h : 1 ≤ x) (h' : x < X) :
      slot act X (hζ.autToPow ℚ) (act i) x = .inl (i,currentCell h h') :=
    slot_here act hi _ (zero_lt_one.trans_le h) ⟨rfl,inside_current h h'⟩
  rw [paired hζ hm act Q w k l _ _ (hu'.trans_le ht) (hv'.trans_le ht),
    AtCut.signed_eq hζ hm act side hi ho ht Q w k l _ _ hu0 hv0 hT hD,H j hu hu',H z hv hv']

end
end Erdos137.Up
#print axioms Erdos137.Up.local_eq
#print axioms Erdos137.Up.absent_whole
#print axioms Erdos137.Up.line_kernel
