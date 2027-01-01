/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
import OriginalStatements

/-!
Theorem 1, Theorem 3 and the three finite estimates in Sections 4 and 9 are
compared with their original statements, including all implicit arguments.
-/

namespace TripleSums

example : @sharp_triple_minimum = @original_sharp_triple_minimum := rfl
example : @linear_cover_sharp_triple_lower = @original_linear_cover_sharp_triple_lower := rfl
example : @two_rectangle_rules = @original_two_rectangle_rules := rfl
example : @priced_rule_bound = @original_priced_rule_bound := rfl
example : @two_rectangle_prices = @original_two_rectangle_prices := rfl

#print axioms sharp_triple_minimum
#print axioms linear_cover_sharp_triple_lower
#print axioms two_rectangle_rules
#print axioms priced_rule_bound
#print axioms two_rectangle_prices

end TripleSums
