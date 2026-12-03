//account balance dynamic model

sig state 
{
	next: lone state,
	has: accountNo->bal
}
one sig rootState extends state {}
sig accountNo {}
sig bal {}
fact
{
	all s:state
	{
		all a:accountNo
		{
			#(a.(s.has)) =1
		}
	}	
	
	all s1:state-rootState
	{	
			one s2:state {
			s1 in s2.next			
			and
			one a:accountNo, b:bal
			{
				change[s2,s1,a,b]
			}
			}
	}
	
	all s:state 
	{
		s in rootState.*next
	}
	
	all s:state 
	{
		s not in s.^next
	}
		

}


pred change (s1,s2:state, a:accountNo, b:bal)
{
		s2.has= ((s1.has  - (a->(a.(s1.has))) )+ (a->b)) 

}

run {} for 5 but 3 accountNo
