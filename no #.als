//n-ary tree done without using Int

//number of possible children per node
sig p {}

sig r {
	//mapping s
	has: node->p
}

sig node {
	nextNode: set node
}
sig root extends node {}
fact {
	//only one root exists
	some u:root | all i:root | i=u


	//only one r exists
	some t:r | 
	{all i:r | i= t}


	//nothing has root in it's next
	not {some k:node | root in k.nextNode}

	//all non-root nodes are some node's child
	all y:node-root | some k:node |
	{y in k.nextNode and not {y in {node-k}.nextNode} }

	//no cycles
	not {some k:node | k in k.^(nextNode)}
	
	//number of elts in g is 3
	//#p =4
	//change the above number to fix  max no of 
	//children per node

	//max so many children
	all n:node 
	{
		all m:n.nextNode 
		{
			some k:m.(r.has)
			{
				{
					not 
					{
						some r:m.(r.has) {r!=k}
					}
				}	
				and
				{
					not 
					{
						some y:n.nextNode 	
						{
							y!=m and 
							y.(r.has) = m.(r.has)
						}
					}
				}




			}
		}
	}
}

assert checkChildrenNo {
	all d:node | #d.nextNode <= #p
}
assert onlyOneRoot {
	#root =1
}
//check onlyOneRoot for 20 but exactly 15 node
//check checkChildrenNo for 10 but exactly 5 node
run {} for 20 but exactly 4 p
