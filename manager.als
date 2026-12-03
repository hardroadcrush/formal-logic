sig compEmp {
	hasEmp: set p
}
//person
sig p {}

enum desig 
{
	ordEmp, manager
}

sig group 
{
	has: p->desig 
}

fact 
{
	//only one compEmp federation
	some j:compEmp | all r:compEmp {j=r}

	//all people added to groups are compEmp
	all r:desig.~(group.has) {r in compEmp.hasEmp}


	//all compEmp hasEmp are in atleast one group
	all r:compEmp.hasEmp
	{
		some k:group 
		{
			r in desig.(~(k.has))
		}
	}

	//all groups have atleast one manager
	all j:group 
	{
		some u:(compEmp.hasEmp).(j.has)
		{
			u=manager
		}
	}

	//a company employee has only one designation in a group
	all i:compEmp.hasEmp
	{
		all j:group 
		{
			i in (j.has).desig implies
				some u:i.(j.has)
				{
					all y:i.(j.has) 
					{
						u=y
					}
				}
		}	
	}

	//if a person is a manager of another dude in one group then,
	//he cannot be the other dude's employee in any group
/*	 not
	{
		some p1,p2: p
		{
			some g1,g2: group 
			{
				{p1.(g1.has) = manager and p2.(g1.has) = ordEmp }
					and
				{p1.(g2.has) = ordEmp and p2.(g2.has) = manager }
			
			}
		}
	}

*/







}

assert noEmpIsPoss 
{
		all r:group | some u:ordEmp| 
			u in p.(r.has)
}


//asserts that no manager is the employee of a person whom he manages
//in any group
assert laagic
{	
	not
	{
		some p1,p2: compEmp.hasEmp
		{
			some g1,g2: group 
			{
				{p1.(g1.has) = manager and p2.(g1.has) = ordEmp }
					and
				{p1.(g2.has) = ordEmp and p2.(g2.has) = manager }
			
			}
		}
	}
}

//laagic but recursive in a sense
assert laagicAdv 
{
	all k:compEmp.hasEmp
	{
		
	}
}





//check laagic for 5 but exactly 2 group, exactly 3 p

run {} for 5 but exactly 2 group 
