import Proofs.Combinatorics.GNRSChannelAnnulusTransfer
import Proofs.Combinatorics.GNRSChannelRingSector

/-!
# Deleting unused chords of every old wheel

The graph of an annulus may lack some chords on either bounding
wheel. Between two vertices of the same wheel the channel uses
only steps of its circuit. Removing all the other chords therefore
leaves the complete system of ordered paths available.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List

variable {V : Type*} {G : SimpleGraph V} {n D a b d r : ℕ}
  {o i : Fin n} {x y : ℕ → Fin n} (U : Channel G n D)

/-- Keep all edges except unused chords on the old wheels. -/
def sparse : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∀ r ≤ D, u ∈ (U.wheel r).rim → v ∈ (U.wheel r).rim →
    Depth.Border (U.wheel r).rim u v
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun r hr m t => (h.2 r hr t m).symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- No radial path contains two distinct vertices on the same
wheel, even when the intermediate list is empty. -/
theorem radial_site (rd : r < D) (ad : a ≤ D) (j : Fin n) {z : V}
    (m : z ∈ Depth.segment (U.start r j) (U.mid r j) (U.stop r j))
    (w : z ∈ (U.wheel a).rim) :
    (a = r ∧ z = U.start r j) ∨ (a = r+1 ∧ z = U.stop r j) := by
  simp only [Depth.segment,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
  rcases m with rfl|h|rfl
  · exact .inl ⟨by_contra fun e => Set.disjoint_left.mp (U.apart _ ad _ rd.le e) w
      ((U.wheel _).sub j (U.first _ rd j)),rfl⟩
  · exact (Set.disjoint_left.mp (U.clear r rd j _ ad) h w).elim
  exact .inr ⟨by_contra fun e => Set.disjoint_left.mp (U.apart _ ad _ rd e) w
    ((U.wheel _).sub j (U.last _ rd j)),rfl⟩

theorem available_sparse : U.Available U.sparse 0 D := by
  refine ⟨by omega,?_,?_⟩
  · intro r _ rd
    have c := (U.wheel r).circuit
    refine ⟨c.nd,c.long,fun x y p => ⟨c.edge p,?_⟩⟩
    intro i hi m _
    by_cases e : i = r
    · subst i; exact .inl p
    exact (Set.disjoint_left.mp (U.apart _ hi r (by omega) e) m p.left).elim
  intro r _ h j
  have rd : r < D := by omega
  have p := U.path r rd j
  refine ⟨p.first,p.last,p.chain.imp_of_mem_imp ?_,p.nd⟩
  intro u v m t e
  refine ⟨e,?_⟩
  intro i hi a b
  have := U.radial_site rd hi j m a
  have := U.radial_site rd hi j t b
  have := e.ne
  grind

def thin : Channel U.sparse n D := U.available_sparse.channel

theorem thin_block (rd : r ≤ D) : (U.thin.wheel r).block = (U.wheel r).block := by
  simpa [thin] using U.available_sparse.channel_block rd

theorem thin_rim (rd : r ≤ D) : (U.thin.wheel r).rim = (U.wheel r).rim := by
  simpa [thin] using U.available_sparse.channel_rim rd

theorem thin_pin (r : ℕ) : U.thin.stop r = U.stop r := by
  change U.stop (0+r) = _
  rw [zero_add]

theorem thin_private (hb : 1 ≤ b) (bd : b ≤ D) :
    U.thin.privatePath a b = U.privatePath a b := by
  simpa [thin] using U.available_sparse.channel_privatePath (a := a) hb bd

theorem thin_sector (ad : a+d ≤ D) (l u : Fin n) :
    U.thin.sector o a d l u = U.sector o a d l u := by
  have eq (i : Fin n) (r) (rd : r ≤ d) : U.thin.base a i r = U.base a i r := by
    rw [base,base,U.thin_block (by omega)]
    change _ ∪ {z | 0 < r ∧ z ∈ nodes (U.mid (0+(a+r-1)) i)} = _
    rw [zero_add]
  exact Set.ext fun _ => ⟨fun ⟨r,h,i,t,u,m⟩ => ⟨r,h,i,t,u,(eq i r h).subset m⟩,
    fun ⟨r,h,i,t,u,m⟩ => ⟨r,h,i,t,u,(eq i r h).symm.subset m⟩⟩

theorem Fan.thin {U : Channel G n D} (h : U.Fan o a d x y) :
    U.thin.Fan o a d x y := ⟨h.pos,h.room,h.gap,h.left,h.right⟩

#print axioms radial_site
#print axioms available_sparse
#print axioms thin_block
#print axioms thin_rim
#print axioms thin_pin
#print axioms thin_private
#print axioms thin_sector
#print axioms Fan.thin

end GNRS.Flat.Channel
