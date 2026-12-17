import PriceExtend
import OAI.NumberTheory.Beal.JetBounds.Extraction
/- The shifted read and upgrade compare to OpenAI's relative overlap method
   in JSP300/relative/SpecExchange.lean. Here both prefixes live on one tuple. -/
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Real FlagOverlap
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
  {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {c : Cut}
  {β : Type} [Finite β] {m n s r N : ℕ} [NeZero m] [NeZero n] [NeZero s] [NeZero r] [NeZero N]
  {R H d : ℝ} {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem gets_front (hs : s ∣ m) (hd : 0 ≤ d) (hH : 0 ≤ H)
    {x : β → W.Val (fun _ => 𝓞 K)} (hx : ∀ i, W.HasTapMod c d 0 (x i)) :
    Gets W c d (front H hs) (reduceTuple m W x) ↔
      ∀ j, W.HasTapMod c (d+H) s (x j) := by
  rw [front,gets_lower hd hx hs,Gets,raw_tap hH,Probe.shift_tap,add_comm,← up_add]
  change W.Has (Probe.mask (I:=c.I) c.J 0 (up (d+H))) (reduceTuple s W x) ↔ _
  rw [World.has_mask_pi (X:=fun _ _ => ModO K s) c.le]
  exact forall_congr' fun j => (World.hasTapMod_iff_mod (hx j).typed (hx j).floor).symm

def examine (d : ℝ) (Q : Tuple L c.J β K m) (f : X → β → 𝓞 K) : Read L (fun _ => A) :=
  ((Q.raw.shift (up d)).focus c.I 0).read (fun _ x j => modO m (f x j))

variable {f : X → β → 𝓞 K} (hf : A.Typed c.I f)

theorem examine_seen (hf : A.Typed c.I f) (Q : Tuple L c.J β K m) (d : ℝ)
    {x : W.Val (fun _ => X)} :
    W.Sees (examine (A:=A) d Q f) x ↔ W.Assigns (fun _ => A) x ∧
      Gets W c d Q (reduceTuple m W (fun j i w => f (x i w) j)) :=
  World.sees_read (.of_forall fun _ _ _ he => congrArg (fun z j => modO m (z j)) (hf he))

theorem examine_ub (hf : A.Typed c.I f) (Q B : Tuple L c.J β K m) (d : ℝ)
    {g : ℝ} (hg : Q.defect B ≤ g) :
    (examine (A:=A) d Q f).UB (examine d B f) (Asymptotic.const u (c.J.mass*g)) := by
  unfold examine
  refine (Probe.read_ub (.of_forall fun _ _ _ he =>
    congrArg (fun z j => modO m (z j)) (hf he)) _ _).weaken ?_
  rw [Probe.defect_focus _ _ _ c.le,Probe.defect_shift,← scale_defect]
  exact (scale_le u c.J).mpr hg

theorem extend_read (hf : A.Typed c.I f) (d : ℝ) (hR : 0 ≤ R) (hH : R ≤ H)
    (hs : s ∣ r) (hr : r ∣ m) (hr' : r ∣ N) (hm : m ∣ n) (hN : N ∣ n)
    (Q : Tuple L c.J β K m) (hQ : Q ≤ front H (hs.trans hr) ⊔ front R hr)
    {gain : ℝ} (hc : gain ≤ Q.cap - (front H (hs.trans hr) : Tuple L c.J β K m).cap) :
    (examine (A:=A) d (L:=L) (c:=c) (front H hN) f).UB
      (examine (c:=c) d (Q.pull (FlagOverlap.lower hm)) f)
      (Asymptotic.const u (c.J.mass *
        (H * (Nat.card β * (Module.finrank ℚ K * (log N - log s))) - gain))) :=
  examine_ub hf _ _ _ (extend_defect hR hH hs hr hr' hm hN Q hQ hc)
end
end Erdos137.Price
#print axioms Erdos137.Price.gets_front
#print axioms Erdos137.Price.extend_read
