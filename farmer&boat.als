//predicate that has to be true for Peace
pred peace
{
	all l1,l2:livingThings
	{
		cannotKill[l1,l2]
	}
}

//l1 cannotKill l2 and vice versa
pred cannotKill(l1,l2:livingThings)
{
	all s:state
	{
		{	
			{l1 in s.b1 and l2 in s.b1} implies
			{
				{
					{l1 in grass and l2 in goat }
						or
					{l2 in grass and l1 in goat }
						or
					{l1 in goat and l2 in wolf }
						or
					{l2 in goat and l1 in wolf }
				}	
				implies
				{
					one h:human 
					{h in s.b1}
				}
			}
		}
		and 
		{	
		{l1 in s.b2 and l2 in s.b2} implies
			{
				{
				
					{l1 in grass and l2 in goat }
						or
					{l2 in grass and l1 in goat }
						or
					{l1 in goat and l2 in wolf }
						or
					{l2 in goat and l1 in wolf }
			
				}	
				implies
				{
					one h:human 
					{h in s.b2}
				}
			}
		}
	}	
}

abstract sig livingThings {}
one sig human extends livingThings {}
one sig grass extends livingThings {}
one sig goat extends livingThings {}
one sig wolf extends livingThings {}

sig state
{
	b1: set livingThings,
	b2: set livingThings,
	next: lone state
}

one sig root extends state {}

fact
{
	//things are in b1 xor b2
	all s:state
	{
		all r:livingThings
		{
			r in s.b1 iff r not in s.b2
		}
	}

	//root state properties
	one r:root
	{
		all k:livingThings
		{
			k in r.b1
		}
	}
	


	//last state properties
	one s1:state
	{
		{
			no s2:state 
			{
				s2 in s1.next
			}
		}
		and
		{
			all r:livingThings
			{
				r in s1.b2
			}
		}
		
	}

	//all states are reachable from root state
	all s:state 
	{
		s in root.*next
	}

	//acyclic
	all s:state
	{
		s not in s.next
	}

	//next state properties
	all s1:state
	{

		all s2:state
		{
			s2 in s1.next implies
			{
				{
					one k:livingThings-human
					{	
						one h:human
						{
							{
								{k in s1.b1 and  h in s1.b1
									and k not in s2.b1
									and h not in s2.b1}
								or
								{k in s1.b2 and  h in s1.b2
									and k not in s2.b2
									and h not in s2.b2}
							}
							and
							{
							/*	all r:livingThings
								{
									{r!=h and r!=k}implies
									{	
										{r in s1.b1 implies r in s2.b1}
										and
										{r in s1.b2 implies r in s2.b2}
									}
								}*/
							}
						}
							
					}
				}
				or
				{
					{
						one k:human
						{
							{k in s1.b1 and k not in s2.b1}
								or
							{k in s1.b2 and k not in s2.b2}
						}
					}
					and
					{
						all p:livingThings-human
						{
							{p in s1.b1 implies p in s2.b1}
							and
							{p in s1.b2 implies p in s2.b2}
						}
					}
					

				}
					
			}	 
		}

	}

}

run peace for 7


