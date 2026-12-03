abstract sig allNode {}
sig node extends allNode {
	value: Int,
	left: one allNode,
	right: one allNode
}
sig nullNode extends allNode {}
one sig root extends node {}

fact {
	//no node has root in it's left or right
	all l:node | root not in l.(left+right)
	
	//all non-root nodes have one parent
	all k:allNode-root | one p:node | 
		{k in p.left} or {k in p.right}

	//a node is exlusively in left or right of parent
	all p:allNode | all r:node | 
		{p in r.left implies p not in r.right}  
		and
		{p in r.right implies p not in r.left}
	
	//value properties for bst by calling a predicate 
	//validValue[root]
		
	//value properties
	all p:node 
	{
		{
			all r:p.left.*(left+right) 
			{
				r not in nullNode implies 
				{
					r.value < p.value
				}
			}
		}
		and 
		{
			all r:p.right.*(left+right) 
			{
				r not in nullNode implies 
				{
					r.value > p.value
				}
			}
		}

	}

	//no cycles
	all r:node | r not in r.^(left+right)

}

/*
//recursion doesn't work apparently
pred validValue(p:node) 
{
	{	p.left not in nullNode implies 
			{
				{p.value > p.left.value}
				and
				{ validValue[p.left] }
			}
	}

	and 
	{	 p.right not in nullNode implies
 			{	
				{p.value < p.right.value}
					and
				{ validValue[p.right] } 
			}
	}	
}
*/

run {} for 15 but exactly 5 node
