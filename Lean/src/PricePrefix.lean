import PriceCapacity
import OAI.NumberTheory.Beal.JetBounds.Lowering
import OAI.NumberTheory.Beal.JetBounds.Tile

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset Real
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {P : Prism p E}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {α : Type} {S : Finset α} {σ : α → Jets.Slot p E} {m : α → ℕ}
  {g : Strip b} {D : Band} {t : ℝ} {k : ℕ}

def prefixRate (p : Nat.Primes) (S : Finset α) (σ : α → Jets.Slot p E)
    (m : α → ℕ) (k : ℕ) :=
  ∑ i ∈ S, (m i:ℝ) * ((k:ℝ) * log p.val / p.val^(σ i).1)

theorem toll_power (P : Prism p E) (S : Finset α) (σ : α → Jets.Slot p E)
    (m : α → ℕ) (k : ℕ) :
    toll P S σ m (↑(p.val^k : ℕ)) = prefixRate p S σ m k := by
  unfold toll prefixRate
  refine sum_congr rfl fun i _ => ?_
  rw [Prism.w,map_natCast,Nat.cast_pow,norm_pow,cp_norm_p,log_pow,log_inv,mul_neg,neg_neg]

theorem prefix_overlap (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hj : ∀ i ∈ S, 2*m i ≤ b.n) (hm : ∀ i ∈ S, 0 < m i)
    (hi : Set.InjOn σ S) (hg : g.High D (pairs P S σ m + prefixRate p S σ m k))
    (hc : g.Ceil t) (ht : 0 ≤ t) (hu : g.Simple) (hk : k ≤ b.n) :
    D.width * prefixRate p S σ m k ≤
      (((tap t : BProbe L I (fun _ => ModO E (p.val^k))).pull
        (down (pow_dvd_pow p.val hk))) ⊓
          (assembled T I S σ m g).pull T.lit).cap := by
  let a : P.R := ↑(p.val^k : ℕ)
  let J := assembled T I S σ m g
  let H := T.C.ker a J
  have hJ : J ≤ T.F I g := assembled_le T I S σ m g
  have hH : H ≤ J := T.C.ker_le a J
  have hceil : H.Ceil t := (T.ceil_F I g hc).of_le (hH.trans hJ)
  have hv (i) (_ : i ∈ S) : P.ev (σ i) a ≠ 0 := by
    unfold a
    rw [map_natCast,Nat.cast_pow]
    exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
  have hcap : (H.pull T.lit).cap = D.width * prefixRate p S σ m k := by
    rw [T.cap_lit hu (hH.trans hJ),show H = T.C.ker a J from rfl,Coeff.cap_ker,
      ← toll_power P]
    rw [← toll_power P] at hg
    exact loss_high T I hs hj hm (pairs_pos ..) (fun _ => assembled_cap T I hs hj hm hi) hv hg
  obtain ⟨Q,hq,hq'⟩ := Frame.lower (T:=T) (pow_dvd_pow p.val hk) hceil ht (T.C.kill_ker a J)
  rw [← hcap]
  refine cap_mono (le_inf ?_ (pull_mono _ hH))
  rw [← hq]
  exact pull_mono _ ((le_tap ht).mpr hq')

theorem prefix_defect (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hj : ∀ i ∈ S, 2*m i ≤ b.n) (hm : ∀ i ∈ S, 0 < m i)
    (hi : Set.InjOn σ S) (hg : g.High D (pairs P S σ m + prefixRate p S σ m k))
    (hc : g.Ceil t) (ht : 0 ≤ t) (hu : g.Simple) (hk : k ≤ b.n) :
    ((tap t : BProbe L I (fun _ => ModO E (p.val^k))).pull
        (down (pow_dvd_pow p.val hk))).defect ((assembled T I S σ m g).pull T.lit) ≤
      k * (Module.finrank ℚ E * (log p.val * t)) - D.width * prefixRate p S σ m k := by
  rw [defect_inf,cap_pull _ _ (surj_down _),cap_tap_prime E p k ht]
  exact sub_le_sub_left (prefix_overlap T I hs hj hm hi hg hc ht hu hk) _

end
end Erdos137.Price
#print axioms Erdos137.Price.prefix_defect
