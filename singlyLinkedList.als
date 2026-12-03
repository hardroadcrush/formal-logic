/*abstract sig node {}

sig ordNode extends node{ value:Int , nextNode: one node}

one sig last extends node{}
fact linkage{
	one k:node | all r:node | r in k.*nextNode
}



run {} for 5
*/
sig node{
next: lone node
}

fact{
one n:node | node= n.*next
one n:node | no n.next
}

run {} for 5 node
