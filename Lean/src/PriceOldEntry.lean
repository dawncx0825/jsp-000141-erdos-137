import PricePriorAssembly
import ScalarFramePriorRecover
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  {A : Env X} {I : Sector} {x : X → 𝓞 E} {v : FinPlace E} {H : ℝ}

set_option maxHeartbeats 1500000 in
theorem old_prefix (hx : A.Typed I x) (hh : 0 ≤ H) (N : ℕ) [NeZero N] :
    WarmUB v 0 (typedPrefix hx H N) 0 (I.mass * (H * log (Nat.card (ModO E N)))) := by
  intro L
  have h := Prior.tap_raise (L:=L.series) (hx.post (modO N)) hh
  rw [up_zero,Read.tap_zero,sub_zero,mul_assoc] at h
  rw [Test.read_zero]
  refine h.mono (Read.le_iff.mpr fun W z hz => ?_) le_rfl
  have ha := hz.assigns
  rw [typedPrefix,Test.read_tap,Tap.sees_read]
  refine ⟨ha,?_⟩
  apply (World.hasTapMod_iff_mod (c:=.full I) (m:=N) (ha.typed (.of_forall fun _ => hx))
    (ha.zero.map (fun _ => x))).mpr
  simp only [Cut.full,Probe.mask_self]
  exact World.has_tap.mpr ⟨ha.typed (.of_forall fun _ => hx.post (modO N)),
    (World.sees_tap.mp hz).2⟩

variable {ι : Type} [Fintype ι] {Y Z G : ℕ}
  (B : Signals ι E Y Z G) {e : ℝ} {K : B.J × ι → ℝ} {f : Parts Y Z → Sector}
  {J : Sector} (F : Group B e K f J) (L : Stage E F.work.env)

theorem old_entries (ht : 0 ≤ H) (N : ℕ) [NeZero N] :
    WarmUB v 0 (rawPrefix B F L N H) 0 (entryBudget B J H N) := by
  have h := WarmUB.sum (v:=v) (S:=univ) fun j _ => WarmUB.sum (S:=univ)
    fun i _ => old_prefix (raw_output_typed B F L j i) ht N
  simp only [sum_const_zero,sum_const,nsmul_eq_mul,card_univ] at h
  unfold entryBudget
  convert h using 1 <;> first | rfl | ring
variable [IsGalois ℚ E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : ι → Actual E) (fee : ι → ℝ)
  (D : ∀ i, LeafData hζ t Y Z (V i) (fee i)) (R : Arrangement hζ V U fee D)

theorem cold_leaf (hx : A.Typed I x) (hh : 0 ≤ H) (m : Mesh t) (W : Actual E)
    (hw : ∀ g, knots 1 t (W g) ⊆ m.s)
    (hb : ∀ g u, 0 < u → (W g).eval u = 0 ∨ (W g).eval u = 1)
    {κ c : ℝ} (hk : 0 < κ) (hc : 0 < c) :
    WarmUB v 0 (leafWindows hx m W hk hc H) 0
      (I.mass * ((packet hζ 1 t W).B * H)) := by
  have h := WarmUB.sum (S:=univ) fun g _ => WarmUB.sum (S:=m.active W g)
    fun i _ => cold_marker (hx.post (fun z => g • z)) v
      ((m.band i).scale (c*κ) (mul_pos hc hk)) hh
  simp only [sum_const_zero,← mul_sum,← sum_mul,m.active_log hζ W hw hb] at h
  exact h

theorem cold_windows (hh : 0 ≤ B.H) :
    WarmUB v 0 (baseWindows hζ V U fee D R B B.H) 0 (markerBudget hζ V fee D B) := by
  have h := WarmUB.sum (v:=v) (S:=univ) fun j _ => WarmUB.sum (S:=univ)
    fun i _ => cold_leaf hζ ((B.C j).typed i) hh R.m (cells hζ V fee D j)
      (R.bits j.2.1 j.2.2) ((D j.2.1).bit j.2.2) B.hk (factor_pos j)
  simp only [sum_const_zero,Current.mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold markerBudget
  convert h using 1 <;> first | rfl | exact sum_congr rfl fun i _ => by ring
end
end Erdos137.Price
#print axioms Erdos137.Price.old_entries
