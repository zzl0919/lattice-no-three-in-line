import G13161616
import G14151616
import G14161516
import G14161615
import G15141616
import G15151516
import G15151615
import G15161416
import G16131616
import G16141516

namespace Grid.SlabUpper

open Cert61

theorem cases61_excluded : CasesExcluded := by
  intro ps nd box clear mem
  simp only [cases61,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h
  · exact e13161616 ps nd box clear h
  · exact e14151616 ps nd box clear h
  · exact e14161516 ps nd box clear h
  · exact e14161615 ps nd box clear h
  · exact e15141616 ps nd box clear h
  · exact e15151516 ps nd box clear h
  · exact e15151615 ps nd box clear h
  · exact e15161416 ps nd box clear h
  · exact e16131616 ps nd box clear h
  · exact e16141516 ps nd box clear h

theorem slab_upper_60 {k : Nat} (config : HasConfiguration 8 8 4 k) : k ≤ 60 :=
  upper_of_cases_excluded cases61_excluded config

theorem slab_exact_60 : HasConfiguration 8 8 4 60 ∧ ∀ k, HasConfiguration 8 8 4 k → k ≤ 60 :=
  ⟨Grid.box8_8_4_has_60, fun _ => slab_upper_60⟩

#print axioms cases61_excluded
#print axioms slab_exact_60

end Grid.SlabUpper
