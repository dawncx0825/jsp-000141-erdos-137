import ScalarFrameTreeSupply

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {P : Prism v.resPrime K} {b : Budget v.resPrime}
  {T : Jets.Frame L.series P b} {τ : Gal(K/ℚ)}
  {m : ℕ} {I : Sector} {D : Band} {t : ℝ}
  {x : W.Val (fun _ => 𝓞 K)} {j : ℕ} {g : Strip b} [Profiles]

def physical (p : Nat.Primes) (m : ℕ) (D : Band) : Band :=
  D.scale ((p.val:ℝ)^m) (pow_pos (zero_lt_one.trans (prime_gt p)) _)

theorem to_physical (h : g.Wants κ D t) (m : ℕ) :
    g.Wants (freq v κ m) (physical v.resPrime m D) t := by
  refine ⟨h.1,fun r hr hnot => h.2 _ hr ?_⟩
  intro he
  apply hnot
  rw [physical,freq,mul_comm κ,mul_assoc,Band.mul_mem_scale]
  exact he

theorem Emits.realizes {B : Band} {H : ℝ} {c : Cut}
    (r : Ready T) (C : Chart b κ B H) (hm : m ≤ b.shifts) (ht : 0 ≤ t) (hj : 2*j ≤ b.n)
    (h : Emits L W τ c.J (physical v.resPrime m D) j t x)
    (hx : W.Typed c.J x) (hf : W.At 0 x) :
    Polar.actual T W c (m,emb v τ) (C.rect D t) j x := by
  have hh := h.actual r hm ht hj (to_physical (C.wants ht) m) hx hf
  have hb := World.has_res
    (x:=fun i w => modO (v.resPrime.val^b.n) (x i w))
    (P:=((T.jet c.J (m,emb v τ) j (C.rect D t)).pull T.lit).raw.focus c.I 0) c.le
  rw [Probe.res_focus _ _ c.le] at hb
  exact (hb.mp (World.supplies_full.mp hh)).2

end
end Erdos137.Scalar.Frame.Cold
