import PricePay
import UpTapBundle
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Real FlagOverlap Finset
open WindowPrice Profile
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
  {L : ScaledModel v κ} {W : World L.series} {c : Cut}
  {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z] {A : Env X} {B : Env Z}
  {U : Read L.series (fun _ => A.prod B)}
  {β : Type} [Fintype β] {m s r N : ℕ} [NeZero m] [NeZero s] [NeZero r] [NeZero N]
  {R H d : ℝ} {f : Z → β → 𝓞 E}

def stamp (hf : B.Typed c.I f) (H : ℝ) (m : ℕ) : Test E B :=
  ∑ j, Test.tap ⟨c,(fun x => f x j),hf.post (fun z => z j),m⟩ H

theorem stamp_iff (hf : B.Typed c.I f) {x : W.Val (fun _ => Z)}
    (hx : W.Assigns (fun _ => B) x) (H : ℝ) (m : ℕ) :
    W.Sees ((stamp hf H m).read L) x ↔
      ∀ j, W.HasTapMod c H m (fun i w => f (x i w) j) := by
  simp only [stamp,Test.read_sum,World.sees_finset_sup,Test.read_tap,Tap.sees_read,
    hx,true_and,Finset.mem_univ,forall_true_left]

theorem stamp_le (hf : B.Typed c.I f) (hd : 0 ≤ d) (hH : 0 ≤ H) (hN : N ∣ m) :
    (stamp hf (d+H) N).read L ≤
      examine (c:=c) d (front H hN) f := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ha := hx.assigns
  have hh := ((examine_seen hf _ _).mp hx).2
  rw [front,gets_pull hd (hh.mono bot_le),Gets,raw_tap hH,Probe.shift_tap,add_comm,← up_add] at hh
  apply (stamp_iff hf ha _ _).mpr
  intro j
  apply (World.hasTapMod_iff_mod (ha.typed (.of_forall fun _ => hf.post (fun z => z j)))
    (ha.zero.map _)).mpr
  have hh' := (World.has_mask_pi (X:=fun (_ : β) _ => ModO E N) c.le _).mp hh j
  have he (i) (w) : lower hN i (reduceTuple m W (fun j i w => f (x i w) j) i w) j =
      modO N (f (x i w) j) := congrFun (lower_modO hN i (f (x i w))) j
  exact (show (fun i w => lower hN i (reduceTuple m W (fun j i w => f (x i w) j) i w) j) =
     (fun i w => modO N (f (x i w) j)) from funext fun i => funext (he i)) ▸ hh'

theorem pay_one (hf : B.Typed c.I f) (hd : 0 ≤ d) (hR : 0 ≤ R) (hH : R ≤ H)
    (hs : s ∣ r) (hr : r ∣ m) (hr' : r ∣ N)
    (Q : Tuple L.series c.J β E m) (hQ : Q ≤ front H (hs.trans hr) ⊔ front R hr)
    {gain : ℝ} (hc : gain ≤ Q.cap - (front H (hs.trans hr) : Tuple L.series c.J β E m).cap)
    (h : ∀ (W : World L.series) (x : W.Val (fun _ => X × Z)), W.Sees U x →
      let y := fun j i w => f (x i w).2 j
      (∀ j, W.HasTapMod c d 0 (y j)) ∧ Gets W c d Q (reduceTuple m W y)) :
    CanPay U ((stamp hf (d+H) N).read L) (c.J.mass *
      (H * (Nat.card β * (Module.finrank ℚ E * (log N - log s))) - gain)) := by
  have h₁ := dvd_mul_right m N
  have h₂ := dvd_mul_left N m
  have he := extend_read hf d hR hH hs hr hr' h₁ h₂ Q hQ hc
  refine ⟨_,?_,he.mono (stamp_le hf hd (hR.trans hH) h₂) le_rfl⟩
  refine Read.le_iff.mpr fun W x hx => World.sees_right.mpr ⟨hx.assigns,?_⟩
  obtain ⟨hb,hh⟩ := h W x hx
  exact (examine_seen hf _ _).mpr ⟨(World.assigns_prod.mp hx.assigns).2,
    (gets_lower hd hb h₁).mpr hh⟩
end
end Erdos137.Price
#print axioms Erdos137.Price.pay_one
