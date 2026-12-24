module

public import AGP50.Main

/-! Statements and axioms of the main theorems (printed when this file is built). -/

@[expose] public section

open AGP50

#check @core
#check @core_values_irrational
#check @filled_eq
#check @P_polygon
#check @P_covered
#check @P_not_two
#check @P_unique
#check @P_no_rational
#check @exists_rectilinear_polygon_with_irrational_guards

#print axioms core
#print axioms core_values_irrational
#print axioms filled_eq
#print axioms P_polygon
#print axioms P_covered
#print axioms P_not_two
#print axioms P_unique
#print axioms P_no_rational
#print axioms exists_rectilinear_polygon_with_irrational_guards
