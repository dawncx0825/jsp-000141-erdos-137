import ContactTransition
import ContactEstimate

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {P : Prism p F} {Q : Prism p E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x : ℝ} (B : ShiftedJet P (m,φ) c d x) (A : Along (algebraMap F E) P Q)
  [LinearOrder (fiber (algebraMap F E) φ)] (σ : fiber (algebraMap F E) φ)

def levelAt (j : ℕ) (τ : fiber (algebraMap F E) φ) := (if τ < σ then 1 else 0) + j

def localProduct (Q : Prism p E) (m j : ℕ) :=
  priorProduct Q m σ (beforeCut σ) * priorProduct Q m σ (univ.erase σ)^j

theorem product_level (Q : Prism p E) (m j : ℕ) :
    Q.ev (m,σ.val) (∏ τ ∈ univ.erase σ, Q.eta (m,τ.val) ^ levelAt σ j τ) =
      localProduct σ Q m j := by
  rw [_root_.map_prod]
  unfold localProduct priorProduct
  rw [← prod_pow]
  have he : (univ.erase σ).filter (· < σ) = beforeCut σ := by
    ext τ
    simp only [mem_filter,mem_erase,mem_univ,and_true,beforeCut,true_and]
    exact ⟨And.right,fun h => ⟨h.ne,h⟩⟩
  rw [← he,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun τ _ => ?_
  rw [_root_.map_pow,levelAt,pow_add]
  split <;> simp

def subRow := A.map B.V + A.factor m φ * A.map B.Z

structure Turn (j : ℕ) where
  M : Columns Q.R
  H : Prepared Q (m,σ.val) (A.map B.U) (subRow B A) j M
  det : M.det = Q.eta (m,σ.val)^j * ∏ τ ∈ univ.erase σ, Q.eta (m,τ.val)^levelAt σ j τ
  kern : ∀ a b, M.spans a b ↔ ∀ τ : fiber (algebraMap F E) φ,
    Q.eta (m,τ.val)^levelAt σ j τ ∣ B.liftedRow A a b
  diag : Q.ev (m,σ.val) M.d / Q.ev (m,σ.val) (A.map B.U) =
    localProduct σ Q m j / Q.ev (m,σ.val) H.a
  symm : ∀ n (z : Fin (n+1) → Q.R),
    (∀ l : Fin (n+1), Q.eta (m,σ.val)^l.val ∣ Scalar.total n H.a H.b M.c M.d z l.val) ↔
      ∀ l : Fin (n+1), Q.eta (m,σ.val)^l.val ∣ z l

theorem turn_exists (j : ℕ) : Nonempty (Turn B A σ j) := by
  let f (τ : fiber (algebraMap F E) φ) : Slot p E := (m,τ.val)
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Prod.snd h)
  have hu (τ) : Q.ev (f τ) (A.map B.U) ≠ 0 := by
    unfold f
    rw [A.ev,mem_fiber.mp τ.property]
    exact norm_pos_iff.mp (B.normU.symm ▸ exp_pos _)
  obtain ⟨M,H,hM,hk,hd,hs⟩ := transition Q f (fun _ => A.map B.U) (fun _ => subRow B A)
    hi hu (levelAt σ j) σ
  have e : levelAt σ j σ = j := by simp [levelAt]
  let H' : Prepared Q (m,σ.val) (A.map B.U) (subRow B A) j M :=
    ⟨H.a,H.b,H.left.trans (congrArg (fun l : ℕ => Q.eta (f σ)^l * H.a) e),
      H.right.trans (congrArg (fun l : ℕ => Q.eta (f σ)^l * H.b) e),H.live,H.gone⟩
  refine ⟨⟨M,H',?_,?_,?_,hs⟩⟩
  · rw [e] at hM
    exact hM
  · intro a b
    rw [hk]
    simp only [admitted,mem_univ,forall_const,f,ShiftedJet.liftedRow,subRow]
  · rw [← product_level]
    exact hd

end
end Erdos137.Relative
#print axioms Erdos137.Relative.turn_exists
