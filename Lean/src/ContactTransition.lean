import ContactKernel

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Finset
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {Q : Prism p E}
  {i : Slot p E} {U V : Q.R} {j : ℕ} {M : Columns Q.R} (H : Prepared Q i U V j M)

theorem Prepared.diagonal {t : Q.R} (ht : M.det = Q.eta i^j*t) (hu : Q.ev i U ≠ 0) :
    Q.ev i M.d / Q.ev i U = Q.ev i t / Q.ev i H.a := by
  have he := congrArg (Q.ev i) (H.det_eq ht)
  rw [map_sub,map_mul,map_mul,map_mul,H.gone,zero_mul,sub_zero] at he
  rw [div_eq_div_iff hu H.live]
  exact (mul_comm _ _).trans (he.trans (mul_comm _ _))

theorem Prepared.symmetric_kernel {t : Q.R} (ht : M.det = Q.eta i^j*t)
    (hu : Q.ev i U ≠ 0) (hn : Q.ev i t ≠ 0) (n : ℕ) (z : Fin (n+1) → Q.R) :
    (∀ k : Fin (n+1), Q.eta i^k.val ∣ Scalar.total n H.a H.b M.c M.d z k.val) ↔
      ∀ k : Fin (n+1), Q.eta i^k.val ∣ z k := by
  have hd : Q.ev i M.d ≠ 0 := by
    intro e
    have h := H.diagonal ht hu
    rw [e,zero_div] at h
    exact (div_ne_zero hn H.live) h.symm
  apply Scalar.full_kernel n (Q.ev i) (Q.ker i) _ H.live ((Q.ker ..).mp H.gone) hd
  intro k _ x hx
  obtain ⟨w,hw⟩ := hx
  rw [pow_succ,mul_assoc] at hw
  exact ⟨w,(mul_cancel_left_mem_nonZeroDivisors (pow_mem (Q.eta_regular i) k)).mp hw⟩

variable (Q) {J : Type*} [Fintype J] [DecidableEq J] (σ : J → Slot p E) (u v : J → Q.R)

theorem transition (hi : Function.Injective σ) (hu : ∀ j, Q.ev (σ j) (u j) ≠ 0)
    (k : J → ℕ) (e : J) :
    ∃ M : Columns Q.R, ∃ H : Prepared Q (σ e) (u e) (v e) (k e) M,
      let t := ∏ j ∈ univ.erase e, Q.eta (σ j) ^ k j
      M.det = Q.eta (σ e)^(k e)*t ∧
      (∀ x y, M.spans x y ↔ admitted Q σ u v univ k x y) ∧
      Q.ev (σ e) M.d / Q.ev (σ e) (u e) = Q.ev (σ e) t / Q.ev (σ e) H.a ∧
      ∀ n (z : Fin (n+1) → Q.R),
        (∀ l : Fin (n+1), Q.eta (σ e)^l.val ∣ Scalar.total n H.a H.b M.c M.d z l.val) ↔
        ∀ l : Fin (n+1), Q.eta (σ e)^l.val ∣ z l := by
  obtain ⟨M,hM,hs⟩ := kernel_basis Q σ u v hi hu univ k
  let t := ∏ j ∈ univ.erase e, Q.eta (σ j) ^ k j
  have ht : Q.ev (σ e) t ≠ 0 := by
    unfold t
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [map_pow]
    exact pow_ne_zero _ (Q.ev_eta_ne (fun he => (mem_erase.mp hj).1 (hi he).symm))
  rw [← mul_prod_erase univ (fun j => Q.eta (σ j)^k j) (mem_univ e)] at hM
  have ha := (hs M.a M.c).mp ⟨1,0,by simp,by simp⟩ e (mem_univ _)
  have hb := (hs M.b M.d).mp ⟨0,1,by simp,by simp⟩ e (mem_univ _)
  obtain ⟨N,hN,hk,⟨H⟩⟩ := prepare Q (σ e) (u e) (v e) (k e) M hM (hu e) ht ha hb
  have hd := hN.trans hM
  exact ⟨N,H,hd,fun x y => (hk x y).trans (hs x y),H.diagonal hd (hu e),
    H.symmetric_kernel hd (hu e) ht⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.transition
