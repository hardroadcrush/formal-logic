//a staircase exists
//there may be a few robots on the stairs
//each robot has a destination to reach (up or down)
//they can move one step at a time
//is it possible for all the robots to reach where they want to?	

abstract sig slab {}

one sig slab1 extends slab {}

one sig slab2 extends slab {}

sig state
{
	nextState: lone state,
	hasSlab: slab-> robot,
	hasStair: stair->robot
}

sig stair {
	next
}

sig robot 
{
	dest: one destn
}

enum destn
{
	up, down
}

one sig rootState extends state {}

fact 
{
	//all states are reachable from rootState
	//the state progression is acyclic
	all s:state
	{
		s in rootState.*nextState
		s not in s.^nextState
	}

	
	
	
	

}

pred change(){}

let stairCap = 2
