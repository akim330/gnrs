import Proofs.Combinatorics.GNRSCylinderSheets
import Proofs.Combinatorics.GNRSChannelAnnulusArm
import Proofs.Combinatorics.GNRSChannelRingBetween

/-!
# Cutting the real channel at prescribed column indices

Take the outgoing point on the first wheel and the incoming
point on the last. These need not equal the other contacts on
their blocks. The open path misses both wheels.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}


namespace Channel
variable (U : Channel P n d) {b : ℕ}
omit [Fintype V]

lemma radial_sub (ab : a < b) (bd : b ≤ d) (i : Fin n) :
    nodes (U.start a i :: U.stem a b i) ⊆ U.privatePath a b i := by
  intro z m
  rcases List.mem_cons.mp m with rfl|g
  · exact .inr ⟨a,le_rfl,ab,.inl (U.first a (by omega) i)⟩
  rcases U.stem_sub ab bd i g with h|rfl|⟨r,s,t,u⟩
  · exact .inr ⟨a,le_rfl,ab,.inr h⟩
  · exact .inl rfl
  exact .inr ⟨r,by omega,t,u⟩

lemma radial (ab : a < b) (bd : b ≤ d) (i : Fin n) :
    ∃ M, Line P (U.start a i) (U.stop (b-1) i)
        (Depth.segment (U.start a i) M (U.stop (b-1) i)) ∧
      nodes (Depth.segment (U.start a i) M (U.stop (b-1) i)) ⊆ U.privatePath a b i ∧
      nodes M ⊆ U.column a b i \ nodes (U.wheel a).rim := by
  have p := U.stem_line ab bd i
  have ne : U.start a i ≠ U.stop (b-1) i := fun m =>
    Set.disjoint_left.mp (U.apart a (by omega) b bd ab.ne)
      ((U.wheel a).sub _ (U.first a (by omega) i)) (m.symm ▸ U.stop_rim (by omega) bd i)
  obtain ⟨M,e⟩ := path_form p.first p.last ne
  have r := U.radial_sub ab bd i
  have n := (List.nodup_append'.mp (List.nodup_cons.mp (e ▸ p.nd)).2).2.2
  refine ⟨M,by rw [e] at p; exact p,by rw [e] at r; exact r,?_⟩
  intro z m
  have s : z ∈ U.stem a b i := by
    rw [(List.cons.inj e).2]
    exact List.mem_append_left _ m
  exact ⟨(r (List.mem_cons_of_mem _ s) : _ ∨ _).resolve_left
    (fun f => n m (List.mem_singleton.mpr f)),Set.disjoint_left.mp (U.stem_clear ab bd i) s⟩

lemma private_extend {p q : ℕ} (ap : p ≤ a) (ab : a ≤ b) (bq : b < q)
    (hb : 1 ≤ b) (bd : b ≤ d) (i : Fin n) : U.privatePath a b i ⊆ U.column p q i := by
  rintro z (rfl|⟨r,h,g,m⟩)
  · exact ⟨b,by omega,bq,.inl (U.stop_block hb bd i)⟩
  exact ⟨r,by omega,by omega,m⟩

#print axioms radial_sub
#print axioms radial
#print axioms private_extend

end Channel
end GNRS.Flat
