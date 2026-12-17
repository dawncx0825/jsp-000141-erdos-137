import PriceReload

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {I : Sector} {β : Type} [Finite β] (n : ℕ) {m s : ℕ}

theorem shiftIn_drop (h : s ∣ m) (i : ι) (x : β → ModO K m) :
    FlagOverlap.lower (Nat.mul_dvd_mul_left n h) i (shiftIn n m i x) =
      shiftIn n s i (FlagOverlap.lower h i x) := by
  funext k
  change down (Nat.mul_dvd_mul_left n h) i (insertZero n m (x k)) =
    insertZero n s (down h i (x k))
  obtain ⟨y,hy⟩ := modO_surjective (x k)
  rw [← hy,insertZero_modO,down_modO,down_modO,insertZero_modO]

theorem shiftIn_tail {p : Nat.Primes} {b : Budget p} (i : ι) (x : β → b.alphabet K) :
    FlagOverlap.lower (dvd_mul_left (p.val ^ b.n) n) i (shiftIn n _ i x) =
      scaleTuple (b:=b) n i x := by
  funext k
  change down (dvd_mul_left (p.val ^ b.n) n) i (insertZero n _ (x k)) =
    modO _ (n:𝓞 K) * x k
  obtain ⟨y,hy⟩ := modO_surjective (x k)
  rw [← hy,insertZero_modO,down_modO,map_mul]

variable [NumberField K] [NeZero n] {p : Nat.Primes} {b : Budget p} {l : ℕ}
  {U H : ℝ}

theorem restore (hd : l ≤ b.n)
    (J : BProbe L I (fun _ => β → b.alphabet K))
    (A : BProbe L I (fun _ => β → ModO K (n * p.val ^ b.n)))
    (q : BProbe L I (fun _ => β → ModO K (p.val ^ l)))
    (hu : 0 ≤ U) (hh : U ≤ H) (hj : J.Ceil H) (ha : A.Ceil H) (hq : q.Ceil U)
    (hm : q.pull (FlagOverlap.lower (pow_dvd_pow p.val hd)) ≤ J.pull (scaleTuple n))
    (hf : q.pull (FlagOverlap.lower (pow_dvd_pow p.val hd)) ≤ A.pull (shiftIn n _)) :
    let F := (tap H : BProbe L I (fun _ => β → ModO K n)).pull
      (FlagOverlap.lower (dvd_mul_right n (p.val ^ b.n)))
    ∃ Q : BProbe L I (fun _ => β → ModO K (n*p.val^b.n)), F ≤ Q ∧ Q.Ceil H ∧
      Q.cap = F.cap + q.cap ∧ Q ≤ F ⊔ A ∧
      Q ≤ F ⊔ J.pull (FlagOverlap.lower (dvd_mul_left (p.val^b.n) n)) ∧
      Q ≤ F ⊔ (tap U : BProbe L I (fun _ => β → ModO K (n*p.val^l))).pull
        (FlagOverlap.lower (Nat.mul_dvd_mul_left n (pow_dvd_pow p.val hd))) := by
  intro F
  have d := pow_dvd_pow p.val hd
  have hH := hu.trans hh
  obtain ⟨Q,hQ,hc,_,he,hs⟩ := reload n (p.val^b.n) (q.pull (FlagOverlap.lower d)) hH
    ((hq.pull hu _).mono hh)
  rw [cap_pull _ _ (FlagOverlap.surj_lower _ d)] at he
  refine ⟨Q,hQ,hc,he,hs A ha hf,hs _ (hj.pull hH _) ?_,hs _ (((ceil_tap hu).pull hu _).mono hh) ?_⟩
  · rw [pull_pull]
    exact hm.trans_eq (pull_congr J (.of_forall fun i x => (shiftIn_tail (b:=b) n i x).symm))
  · have hle : q ≤ (tap U : BProbe L I (fun _ => β → ModO K (n*p.val^l))).pull
        (shiftIn n (p.val^l)) := by
      rw [tap_pull_inj _ hu (shiftIn_inj n (p.val^l))]
      exact (le_tap hu).mpr hq
    refine (pull_mono (FlagOverlap.lower d) hle).trans_eq ?_
    rw [pull_pull,pull_pull]
    exact pull_congr _ (.of_forall fun i x => (shiftIn_drop n d i x).symm)

end
end Erdos137.Price
#print axioms Erdos137.Price.restore
