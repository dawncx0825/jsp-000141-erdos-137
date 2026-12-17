import PricePrefix
import PriceWarm

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets WindowPrice Real
open scoped Classical
noncomputable section
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  {v : FinPlace E} {κ : ℝ} (hk : 0 < κ) (I : Sector) (D : Band) (t : ℝ) (x : X → 𝓞 E)
  {d : ℕ} (S : Finset (Branch E d))

def tapPrefix (n : ℕ) : Test E (Env.atom I X) := Test.tap ⟨.full I,x,Env.typed_atom,n⟩ t

variable {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime E}
  {T : Frame L.series P b} {g : Strip b}

theorem prefix_read (m : ℕ) [NeZero m] (ht : 0 ≤ t) :
    (tapPrefix I t x m).read L = (tap t : BProbe L.series I (fun _ => ModO E m)).read
      (fun _ y => modO m (x y)) := by
  refine Read.ext fun W y hy => ?_
  obtain ⟨ha,hb⟩ := World.assigns_atom.mp hy
  have h₁ : W.Typed I (fun i w => x (y i w)) := ha.map (fun _ => x)
  have h₂ : W.At 0 (fun i w => x (y i w)) := hb.map (fun _ => x)
  rw [tapPrefix,Test.read_tap,Tap.sees_read,BProbe.sees_read,raw_tap ht]
  exact and_congr_right fun _ => by
    simpa only [Cut.full,Probe.mask_self] using
      World.hasTapMod_iff_mod (c:=.full I) (d:=t) (m:=m) h₁ h₂

theorem firstWindows_ge (h : Ready T) (hs : d ≤ b.shifts) (hf : g.Flat D t) :
    (assembled T I S (realSlot v) (fun _ => 1) g).read (fun i y => T.global i (x y)) ≤
      (firstWindows I D t x S v hk).read L := by
  refine Read.le_iff.mpr fun W y hy => ?_
  have ha := hy.assigns
  obtain ⟨ht,hz⟩ := World.assigns_atom.mp ha
  let f : W.Val (fun _ => 𝓞 E) := fun i w => x (y i w)
  have hb : W.Supplies (.full I) ⊥ (T.push W f) := by
    rw [World.supplies_bot]
    exact World.has_tap.mpr ⟨ht.map (fun i z => T.global i (x z)),hz.map (fun i z => T.global i (x z))⟩
  refine BProbe.sees_read.mpr ⟨ha,World.supplies_full.mp ((World.supplies_finset_sup hb).mpr ?_)⟩
  simp only [firstWindows,Test.read_sum,World.sees_finset_sup,Test.read_win,Win.sees_read,ha,
    true_and,Win.slope_one (w := Win.marker _ _ _) rfl,Band.lid_zero] at hy
  intro i hi
  let R := D.scale (freq v κ i.1.val) (freq_pos hk)
  have ho : L.RealizesProfile W (.full I) (R.up 0 t) ((i.2⁻¹)⁻¹ • f) := by
    rw [inv_inv]
    exact hy i hi
  refine h.of_realizesProfile ((Nat.le_of_lt_succ i.1.isLt).trans hs)
    ho (R.window_up ..) (fun r hr => ?_)
  rw [hf.2 r hr]
  by_cases hd : r ∈ D
  · rw [R.up_of_mem _ _ ((D.mul_mem_scale _ _).mpr hd),D.up_of_mem _ _ hd]
  · rw [R.up_of_notMem _ _ (mt (D.mul_mem_scale _ _).mp hd),D.up_of_notMem _ _ hd]

variable [IsGalois ℚ E]

theorem warm_prefix (A : WindowPrice.System E) (hP : P.Lifts) (k : ℕ)
    (ht : 0 ≤ t) (hd : D.hi ≤ v.resPrime.val * D.lo)
    (hh : pairs P S (realSlot v) (fun _ => 1) +
      prefixRate v.resPrime S (realSlot v) (fun _ => 1) k ≤ D.lo * t)
    (Y : Test E (Env.atom I X)) (hy : firstWindows I D t x S v hk ≤ Y) :
    (A.W v κ).cost (Y + tapPrefix I t x (v.resPrime.val^k)) ≤
      (A.W v κ).cost Y + I.mass * (k * (Module.finrank ℚ E * (log v.resPrime.val * t)) -
        D.width * prefixRate v.resPrime S (realSlot v) (fun _ => 1) k) := by
  refine (A.W_transfer v hk).cost_le_of_ub fun L => ?_
  obtain ⟨b,T,h,he,hs,hn⟩ := available (Erdos364.Relative.available_fixed v P hP)
    L hk (D.hi*t) d (max 2 k)
  have hf := Strip.rect_flat (b:=b) ht he
  have hk' := (le_max_right _ _).trans hn
  let G := assembled T I S (realSlot v) (fun _ => 1) (Strip.rect b D t)
  let J : BProbe L.series I (fun _ => ModO E (v.resPrime.val^b.n)) :=
    (tap t : BProbe L.series I (fun _ => ModO E (v.resPrime.val^k))).pull
        (down (pow_dvd_pow v.resPrime.val hk'))
  let y := fun (_ : L.ι) (a : X) => modO (v.resPrime.val^b.n) (x a)
  have hg : (Strip.rect b D t).High D (pairs P S (realSlot v) (fun _ => 1) +
      prefixRate v.resPrime S (realSlot v) (fun _ => 1) k) := by
    refine ⟨hf.onBand,fun r hr => ?_⟩
    rw [hf.of_mem hr]
    exact hh.trans (mul_le_mul_of_nonneg_right hr.1 ht)
  have hp := prefix_defect T I (fun i _ => (Nat.le_of_lt_succ i.1.isLt).trans hs)
    (fun _ _ => (le_max_left _ _).trans hn) (fun _ _ => one_pos) (realSlot_inj v).injOn hg
    hf.ceil ht (hf.onBand.simple hd) hk'
  have ha : (G.pull T.lit).read y ≤ Y.read L := by
    rw [read_pull]
    refine (firstWindows_ge hk I D t x S h hs hf).trans ?_
    obtain ⟨Z,rfl⟩ := exists_add_of_le hy
    rw [Test.read_add]
    exact le_sup_left
  have hu : (J.read y).UB ((G.pull T.lit).read y) (scale L.U I (J.defect (G.pull T.lit))) := by
    rw [scale_defect]
    exact Probe.read_ub atom_typed .. 
  have ha' := (hu.weaken ((scale_le L.U I).mpr hp)).sup_left (Y.read L)
  rw [sup_eq_left.mpr ha] at ha'
  rw [Test.read_add,prefix_read I t x _ ht]
  have hj : J.read y = (tap t : BProbe L.series I (fun _ => ModO E (v.resPrime.val^k))).read
      (fun _ a => modO _ (x a)) := by
    simp only [J,read_pull,y,down_modO]
  rw [← hj]
  exact ha'

end
end Erdos137.Price
#print axioms Erdos137.Price.warm_prefix
