import ContactPacket

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {P : Prism p F} {Q : Prism p E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x : ℝ} (B : ShiftedJet P (m,φ) c d x) (A : Along (algebraMap F E) P Q)

abbrev Branch (E : Type) [Field E] [NumberField E] [Algebra F E] (φ : F →+* ℂ_[p]) :=
  ↥(fiber (algebraMap F E) φ)

/-- All preceding frequencies and the entire fiber above the same base embedding. -/
structure Past (Q : Prism p E) (φ : F →+* ℂ_[p]) (m : ℕ) where
  U : Fin m → Q.R
  V : Fin m → Q.R
  k : ℕ → ℕ
  live : ∀ i : Fin m, ∀ σ : Branch E φ, Q.ev (i.val,σ.val) (U i) ≠ 0

variable (W : Past Q φ m)

def Past.factor := ∏ i : Fin m, ∏ τ : Branch E φ, Q.eta (i.val,τ.val) ^ W.k i.val
def Past.accepts (a b : Q.R) := ∀ i : Fin m, ∀ τ : Branch E φ,
  Q.eta (i.val,τ.val)^W.k i.val ∣ W.U i * a + W.V i * b

def Past.cost (σ : Branch E φ) :=
  ∑ i : Fin m, ∑ τ : Branch E φ, W.k i.val * price (Q.ev (m,σ.val) (Q.eta (i.val,τ.val)))

theorem Past.factor_ne (σ : Branch E φ) : Q.ev (m,σ.val) W.factor ≠ 0 := by
  unfold factor
  rw [map_prod]
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  rw [map_prod]
  refine prod_ne_zero_iff.mpr fun τ _ => ?_
  rw [map_pow]
  exact pow_ne_zero _ (Q.ev_eta_ne (fun e => i.isLt.ne' (congrArg Prod.fst e)))

theorem Past.price_factor (σ : Branch E φ) :
    price (Q.ev (m,σ.val) W.factor) = W.cost σ := by
  have hn := W.factor_ne σ
  unfold factor at hn ⊢
  rw [map_prod] at hn ⊢
  rw [price,norm_prod,log_prod,← sum_neg_distrib]
  · refine sum_congr rfl fun i hi => ?_
    have hn' := prod_ne_zero_iff.mp hn i hi
    rw [map_prod] at hn' ⊢
    rw [norm_prod,log_prod,← sum_neg_distrib]
    · refine sum_congr rfl fun τ _ => ?_
      rw [map_pow,norm_pow,log_pow,price,mul_neg]
    · exact fun τ hτ => norm_ne_zero_iff.mpr (prod_ne_zero_iff.mp hn' τ hτ)
  · exact fun i hi => norm_ne_zero_iff.mpr (prod_ne_zero_iff.mp hn i hi)

variable [LinearOrder (Branch E φ)] (σ : Branch E φ)

structure FullTurn (j : ℕ) where
  M : Columns Q.R
  H : Prepared Q (m,σ.val) (A.map B.U) (subRow B A) j M
  det : M.det = Q.eta (m,σ.val)^j *
    ((∏ τ ∈ univ.erase σ, Q.eta (m,τ.val)^levelAt σ j τ) * W.factor)
  kern : ∀ a b, M.spans a b ↔
    (∀ τ : Branch E φ, Q.eta (m,τ.val)^levelAt σ j τ ∣ B.liftedRow A a b) ∧ W.accepts a b
  diag : Q.ev (m,σ.val) M.d / Q.ev (m,σ.val) (A.map B.U) =
    localProduct σ Q m j * Q.ev (m,σ.val) W.factor / Q.ev (m,σ.val) H.a
  symm : ∀ n (z : Fin (n+1) → Q.R),
    (∀ l : Fin (n+1), Q.eta (m,σ.val)^l.val ∣ Scalar.total n H.a H.b M.c M.d z l.val) ↔
      ∀ l : Fin (n+1), Q.eta (m,σ.val)^l.val ∣ z l

theorem fullTurn_exists (j : ℕ) : Nonempty (FullTurn B A W σ j) := by
  let J := Branch E φ ⊕ Fin m × Branch E φ
  let e : J := Sum.inl σ
  let f : J → Slot p E := Sum.elim (fun τ => (m,τ.val)) (fun t => (t.1.val,t.2.val))
  let u : J → Q.R := Sum.elim (fun _ => A.map B.U) (fun t => W.U t.1)
  let v : J → Q.R := Sum.elim (fun _ => subRow B A) (fun t => W.V t.1)
  let k : J → ℕ := Sum.elim (levelAt σ j) (fun t => W.k t.1.val)
  have hi : Function.Injective f := by
    rintro (τ|⟨i,τ⟩) (ρ|⟨l,ρ⟩) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.snd h))
    · exact False.elim (l.isLt.ne' (congrArg Prod.fst h))
    · exact False.elim (i.isLt.ne (congrArg Prod.fst h))
    · exact congrArg Sum.inr (Prod.ext (Fin.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))
  have hu (t) : Q.ev (f t) (u t) ≠ 0 := by
    rcases t with τ|⟨i,τ⟩
    · change Q.ev (m,τ.val) (A.map B.U) ≠ 0
      rw [A.ev,mem_fiber.mp τ.property]
      exact norm_pos_iff.mp (B.normU.symm ▸ exp_pos _)
    · exact W.live i τ
  have he : k e = j := by simp [k,e,levelAt]
  have ht : (∏ t ∈ univ.erase e, Q.eta (f t)^k t) =
      (∏ τ ∈ univ.erase σ, Q.eta (m,τ.val)^levelAt σ j τ) * W.factor := by
    apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem (Q.eta_regular (f e)) (k e))).mp
    rw [mul_prod_erase univ (fun t => Q.eta (f t)^k t) (mem_univ e),Fintype.prod_sum_type,Fintype.prod_prod_type,
      ← mul_assoc]
    congr 1
    exact (mul_prod_erase univ (fun τ => Q.eta (m,τ.val)^levelAt σ j τ) (mem_univ σ)).symm
  obtain ⟨M,H,hM,hk,hd,hs⟩ := transition Q f u v hi hu k e
  let H' : Prepared Q (m,σ.val) (A.map B.U) (subRow B A) j M :=
    ⟨H.a,H.b,H.left.trans (congrArg (fun l : ℕ => Q.eta (f e)^l * H.a) he),
      H.right.trans (congrArg (fun l : ℕ => Q.eta (f e)^l * H.b) he),H.live,H.gone⟩
  refine ⟨⟨M,H',?_,?_,?_,hs⟩⟩
  · rw [he,ht] at hM
    exact hM
  · intro a b
    rw [hk]
    simp only [admitted,mem_univ,forall_const,Sum.forall,Prod.forall,f,u,v,k,Sum.elim_inl,
      Sum.elim_inr,ShiftedJet.liftedRow,subRow,Past.accepts,J]
  · rw [ht,map_mul] at hd
    rw [← product_level]
    exact hd

end
end Erdos137.Relative
#print axioms Erdos137.Relative.fullTurn_exists
#print axioms Erdos137.Relative.Past.price_factor
