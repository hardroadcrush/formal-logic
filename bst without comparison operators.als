//valid values
sig vval {}


// a>b
pred IsGreater( a:vval, b:vval) {}

sig node {
	val: set vval,
	left: set node,
	right: set node
}

sig root extends node {}

fact {
	//value properties

	//all valid values are either greater or less than each other
	all v1,v2:vval 
	{	v1 !=v2 implies
		{
			{IsGreater[v1,v2] or IsGreater[v2,v1]}
			and
			not {IsGreater[v1,v2] and IsGreater[v2,v1]}
		}
	}
	
	//all valid values are in some node	
	all v:vval 
	{
		some r:node 
		{
			v in r.val 	
			and
			v not in {node-r}.val
		}
	}


	//tree properties

	//all non-root nodes have one parent
	all r:node-root 
	{
		some k:node-r 
		{
			r in k.left or r in k.right
		
			and
		
			r not in {node-k}.(left+right)
		
		}
	
	}

	//root properties

	//root has no parent
	all r:root
	{
		not
		{
			some p:node 
			{
				r in p.(left+right)
			}
		}
	}

	//only one root
	some r:root 
	{
		all p:root 
		{
			r=p
		}
	}

	//bst properties
	all k:node 
	{
		{	some u:node | u in k.left implies
			all r:node.left.*(left+right)
			{
				IsGreater[k.val, r.val]
			}
		}		
		and 	
		{	some u:node | u in k.right implies
			all r:node.right.*(left+right)
			{
				IsGreater[r.val, k.val]
			}
		}


	}

	/*
	val: one vval,
	left: lone node,
	right: lone node
	*/
	//assuring the above stuff
	all r:node 
	{
		some k:r.val
		{
			all p:r.val
			{
				p=k
			}
		}
	}

	all r:node 
	{
		{
			all i:node
			{
				i not in r.left
			}
		}
		or
		{
			some k:r.left 
			{
				all p: r.left
				{
					p=k
				}
			}
		}
		
	}

	all r:node 
	{
		{
			all i:node
			{
				i not in r.right
			}
		}
		or
		{
			some k:r.right 
			{
				all p: r.right
				{
					p=k
				}
			}
		}
		
	}

}

run {} for 5
