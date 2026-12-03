abstract sig allNode{}

sig node extends allNode{
	next: one allNode
}

one sig last extends allNode{}

fact{
	//two distinct nodes should not have same next
	all n1,n2 :node | (n1!=n2) implies (n1.next != n2.next)	
	
	//last node is reachable from every node in the node set 
	all n :node | last in n.*next 

	//one node is not reachable from any other node
	one x:allNode | all y:allNode |x not in y.^next
	

	all x:node | one y:allNode |x.next in y

}
pred show(){}

run {} for 8
