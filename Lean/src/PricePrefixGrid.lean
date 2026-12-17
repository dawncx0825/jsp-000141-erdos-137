import PricePrefix
import OAI.NumberTheory.Beal.JetBounds.Mark

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset Real
open scoped Classical
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {P : Prism p E}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {α : Type} {S : Finset α} (g : α → Strip b)
  (J : α → BProbe L I T.X) {t : ℝ} {k N R : ℕ} [NeZero N] [NeZero R]

theorem reduce_twice {m n M : ℕ} [NeZero m] [NeZero n] [NeZero M] (hd : m ∣ n)
    (he : n ∣ M) (Q : BProbe L I (fun _ => ModO E m)) :
    (Q.pull (down hd)).pull (down he) = Q.pull (down (hd.trans he)) := by
  rw [pull_pull]
  refine pull_congr _ (.of_forall fun i x => ?_)
  obtain ⟨y,rfl⟩ := modO_surjective x
  simp only [AddMonoidHom.comp_apply,down_modO]

theorem prefix_grid (hJ : ∀ i ∈ S, J i ≤ T.F I (g i))
    (hd : (S : Set α).Pairwise fun i j => Disjoint (g i) (g j))
    (hs : (S.sup g).Simple) (hc : ∀ i ∈ S, (J i).Ceil t) (ht : 0 ≤ t)
    (hk : k ≤ b.n) (hn : p.val^k ∣ N) (hN : N ∣ R) (hR : p.val^b.n ∣ R) :
    ((tap t : BProbe L I (fun _ => ModO E N)).pull (down hN)).defect
      (((S.sup J).pull T.lit).pull (down hR)) ≤
        t * log (Nat.card (ModO E N)) -
          ∑ i ∈ S, T.C.loss (↑(p.val^k:ℕ)) (J i) := by
  let a : P.R := ↑(p.val^k:ℕ)
  let H (i : α) := T.C.ker a (J i)
  have hj (i : α) : H i ≤ J i := T.C.ker_le a (J i)
  have hh (i : α) (hi : i ∈ S) := (hj i).trans (hJ i hi)
  have hcap : (((S.sup H).pull T.lit).pull (down hR)).cap =
      ∑ i ∈ S, T.C.loss a (J i) := by
    rw [cap_pull _ _ (surj_down hR),T.cap_lit hs (T.le_F_sup g H hh),T.additive_split g H hh hd]
    exact sum_congr rfl fun i _ => T.C.cap_ker a (J i)
  rw [defect_inf,cap_pull _ _ (surj_down hN),cap_tap ht,← hcap]
  refine sub_le_sub_left (cap_mono (le_inf ?_ (pull_mono _ (pull_mono _
    (Finset.sup_mono_fun (fun i _ => hj i)))))) _
  rw [pull_finset_sup,pull_finset_sup]
  refine Finset.sup_le fun i hi => ?_
  obtain ⟨Q,hq,hq'⟩ := Frame.lower (T:=T) (pow_dvd_pow p.val hk)
    ((hc i hi).of_le (hj i)) ht (T.C.kill_ker a (J i))
  change ((H i).pull T.lit).pull (down hR) ≤ _
  rw [← hq,reduce_twice]
  have hs' : (Q.pull (down hn)).pull (down hN) ≤
      (tap t : BProbe L I (fun _ => ModO E N)).pull (down hN) :=
    pull_mono _ ((le_tap ht).mpr (hq'.pull ht _))
  rw [reduce_twice] at hs'
  exact hs'

end
end Erdos137.Price
#print axioms Erdos137.Price.prefix_grid
