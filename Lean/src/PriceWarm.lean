import PriceFrame
import GeomTariffCommon
import RelativeAvailable
import OAI.NumberTheory.Beal.WindowPrice.Price
import OAI.NumberTheory.Beal.WindowPrice.Sees
import OAI.NumberTheory.Beal.JetBounds.Tile

/- Rectangles seen in the actual warm system. Uses the OpenAI math
JetBounds.Bridge and WindowPrice APIs, on a fixed lifted prism. -/
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets WindowPrice
open scoped Classical
noncomputable section
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  {v : FinPlace E} {κ : ℝ} (hk : 0 < κ) (I : Sector) (D : Band) (t : ℝ) (x : X → 𝓞 E)
  {d : ℕ} (S : Finset (Branch E d))

def firstWindows (v : FinPlace E) (hk : 0 < κ) : Test E (Env.atom I X) :=
  ∑ i ∈ S, Test.win (Win.marker I (fun y => i.2 • x y) Env.typed_atom)
    (D.scale (freq v κ i.1.val) (freq_pos hk)) t

variable {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime E}
  {T : Frame L.series P b} {g : Strip b}

theorem firstWindows_le (h : Ready T) (hs : d ≤ b.shifts) (hf : g.Flat D t) :
    (firstWindows I D t x S v hk).read L ≤
      (assembled T I S (realSlot v) (fun _ => 1) g).read (fun i y => T.global i (x y)) := by
  refine Read.le_iff.mpr fun W y hy => ?_
  obtain ⟨ha,hp⟩ := BProbe.sees_read.mp hy
  obtain ⟨ht,hz⟩ := World.assigns_atom.mp ha
  let f : W.Val (fun _ => 𝓞 E) := fun i w => x (y i w)
  have hx : W.Supplies (.full I) (assembled T I S (realSlot v) (fun _ => 1) g)
      (T.push W f) := World.supplies_full.mpr hp
  simp only [firstWindows,Test.read_sum,World.sees_finset_sup,Test.read_win,Win.sees_read,ha,
    true_and,Win.slope_one (w := Win.marker _ _ _) rfl,Band.lid_zero]
  intro i hi
  let R := D.scale (freq v κ i.1.val) (freq_pos hk)
  have hu : W.Supplies (.full I) (T.jet I (realSlot v i) 1 g) (T.push W f) :=
    hx.mono (Finset.le_sup (f:=fun i => T.jet I (realSlot v i) 1 g) hi)
  have ht' : W.Typed I f := ht.map (fun _ => x)
  have hz' : W.At 0 f := hz.map (fun _ => x)
  have he (r : ℝ) (hr : 0 < r) : R.up 0 t (freq v κ i.1.val * r) ≤ g r := by
    rw [hf.2 r hr]
    by_cases hd : r ∈ D
    · rw [R.up_of_mem _ _ ((D.mul_mem_scale _ _).mpr hd),D.up_of_mem _ _ hd]
    · rw [R.up_of_notMem _ _ (mt (D.mul_mem_scale _ _).mp hd),D.up_of_notMem _ _ hd]
  have ho := h.realizesProfile (c:=.full I) (τ:=i.2⁻¹) (m:=i.1.val)
    ((Nat.le_of_lt_succ i.1.isLt).trans hs) ht' hz' hu (R.window_up ..) he
  rw [inv_inv] at ho
  exact ho

variable [IsGalois ℚ E]

theorem warm_first (A : WindowPrice.System E) (hP : P.Lifts) (ht : 0 ≤ t)
    (hh : pairs P S (realSlot v) (fun _ => 1) ≤ D.lo * t) :
    (A.W v κ).cost (firstWindows I D t x S v hk) ≤
      I.mass * (massOrder S (fun _ => 1) * (D.len*t) -
        D.width * pairs P S (realSlot v) (fun _ => 1)) := by
  transfer_price A.W_transfer v hk
  intro L
  obtain ⟨b,T,h,he,hs,hn⟩ := available (Erdos364.Relative.available_fixed v P hP)
    L hk (D.hi*t) d 2
  have hf := Strip.rect_flat (b:=b) ht he
  have hg : (Strip.rect b D t).High D (pairs P S (realSlot v) (fun _ => 1)) := by
    refine ⟨hf.onBand,fun r hr => ?_⟩
    rw [hf.of_mem hr]
    exact hh.trans (mul_le_mul_of_nonneg_right hr.1 ht)
  rw [← Asymptotic.const_le (u:=L.U),L.const_testPrice]
  refine (Read.cost_mono (firstWindows_le hk I D t x S h hs hf)).trans
    ((cost_read_le _ _).trans (le_of_eq ?_))
  rw [assembled_cap T I (fun i _ => (Nat.le_of_lt_succ i.1.isLt).trans hs) (fun _ _ => hn)
    (fun _ _ => one_pos) (realSlot_inj v).injOn hg,hf.area,scale_apply]

end
end Erdos137.Price
#print axioms Erdos137.Price.warm_first
